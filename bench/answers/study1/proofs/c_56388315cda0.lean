import FormalConjectures.ErdosProblems.«1008»
/-! Full proof of Erdős 1008 (c = 1/4): deterministic rounding (Maple.sample) + graph wiring. -/
open SimpleGraph Finset
namespace AshFull
open scoped Classical

private theorem prod_mix {α : Type*} (s : Finset α) (i : α) (f : α → ℝ) :
    (∏ j ∈ s, f j) =
      (1-f i) * (∏ j ∈ s, Function.update f i 0 j) +
      f i * (∏ j ∈ s, Function.update f i 1 j) := by
  classical
  by_cases hi : i ∈ s
  · have hprod (t : ℝ) : (∏ j ∈ s, Function.update f i t j) =
        (∏ j ∈ s.erase i, f j) * t := by
      rw [← Finset.prod_erase_mul _ _ hi, Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [hprod, hprod, ← Finset.prod_erase_mul _ _ hi]
    ring
  · have hprod (t : ℝ) : (∏ j ∈ s, Function.update f i t j) = ∏ j ∈ s, f j := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Function.update_of_ne
      rintro rfl
      contradiction
    rw [hprod,hprod]
    ring

private theorem rounding {α : Type*} (D : (α → ℝ) → ℝ)
    (hm : ∀ f i, D f = (1-f i) * D (Function.update f i 0) + f i * D (Function.update f i 1))
    (E : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    ∃ g : α → ℝ, D f ≤ D g ∧ (∀ i ∈ E, g i = 0 ∨ g i = 1) ∧
      (∀ i ∉ E, g i = f i) := by
  classical
  induction E using Finset.induction_on generalizing f with
  | empty => exact ⟨f,le_rfl,by simp,by simp⟩
  | @insert i E hi ih =>
    have step : ∃ t : ℝ, (t = 0 ∨ t = 1) ∧ D f ≤ D (Function.update f i t) := by
      by_cases h : D (Function.update f i 0) ≤ D (Function.update f i 1)
      · refine ⟨1,Or.inr rfl,?_⟩
        have := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hf i).2)
        linarith [hm f i]
      · refine ⟨0,Or.inl rfl,?_⟩
        have := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hf i).1
        linarith [hm f i]
    obtain ⟨t, ht, hstep⟩ := step
    have hft : ∀ j, 0 ≤ Function.update f i t j ∧ Function.update f i t j ≤ 1 := by
      intro j
      by_cases h : j = i
      · subst j; rcases ht with rfl|rfl <;> norm_num
      · simpa [Function.update_of_ne h] using hf j
    obtain ⟨g,hD,hg,he⟩ := ih (Function.update f i t) hft
    refine ⟨g,hstep.trans hD,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · rw [he _ hi, Function.update_self]; exact ht
      · exact hg _ h
    · intro j hj
      have hn : j ≠ i ∧ j ∉ E := by simpa only [Finset.mem_insert, not_or] using hj
      simpa [Function.update_of_ne hn.1] using he _ hn.2

theorem sample {α : Type*} (E : Finset α) (Q : Finset (Finset α))
    (hQ : ∀ q ∈ Q, q.card = 4 ∧ q ⊆ E) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ S ⊆ E, (∀ q ∈ Q, ¬ q ⊆ S) ∧
      (E.card : ℝ)*p - (Q.card : ℝ)*p^4 ≤ (S.card : ℝ) := by
  classical
  let D (f : α → ℝ) := (∑ i ∈ E, f i) - ∑ q ∈ Q, ∏ i ∈ q, f i
  have hm : ∀ f i, D f = (1-f i) * D (Function.update f i 0) + f i * D (Function.update f i 1) := by
    intro f i
    dsimp [D]
    simp only [mul_sub, Finset.mul_sum]
    have h1 : ∑ j ∈ E, f j = (∑ j ∈ E, (1-f i) * Function.update f i 0 j) +
          ∑ j ∈ E, f i * Function.update f i 1 j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simpa using prod_mix {j} i f
    have h2 := Finset.sum_congr (s₁ := Q) (s₂ := Q) rfl (fun q _ => prod_mix q i f)
    rw [Finset.sum_add_distrib] at h2
    linarith only [h1,h2]
  obtain ⟨g,hg,hbin,_⟩ := rounding D hm E (fun _ => p) (fun _ => ⟨hp0,hp1⟩)
  let T := E.filter (fun i => g i = 1)
  let B := Q.filter (fun q => q ⊆ T)
  have hT : ∑ i ∈ E, g i = (T.card : ℝ) := by
    calc ∑ i ∈ E, g i = ∑ i ∈ E, (if g i = 1 then (1:ℝ) else 0) := by
           apply Finset.sum_congr rfl
           intro i hi
           rcases hbin i hi with h | h <;> simp [h]
         _ = _ := by simp [T]
  have hB : ∑ q ∈ Q, ∏ i ∈ q, g i = (B.card : ℝ) := by
    calc ∑ q ∈ Q, ∏ i ∈ q, g i = ∑ q ∈ Q, (if q ⊆ T then (1:ℝ) else 0) := by
           apply Finset.sum_congr rfl
           intro q hq
           by_cases h : q ⊆ T
           · simp only [if_pos h]
             apply Finset.prod_eq_one
             intro i hi
             exact (Finset.mem_filter.mp (h hi)).2
           · simp only [if_neg h]
             obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
             have hzero : g i = 0 := (hbin i ((hQ q hq).2 hi)).resolve_right
               (fun he => hn (Finset.mem_filter.mpr ⟨(hQ q hq).2 hi,he⟩))
             exact Finset.prod_eq_zero hi hzero
         _ = _ := by simp [B]
  have hstart : D (fun _ => p) = E.card*p - Q.card*p^4 := by
    dsimp [D]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.prod_const]
    congr 1
    calc ∑ q ∈ Q, p ^ q.card = ∑ _q ∈ Q, p ^ 4 := by
           exact Finset.sum_congr rfl (fun q hq => by rw [(hQ q hq).1])
         _ = _ := by simp
  change D (fun _ => p) ≤ (∑ i ∈ E, g i) - ∑ q ∈ Q, ∏ i ∈ q, g i at hg
  rw [hstart,hT,hB] at hg
  let pick (q : Finset α) (hq : q ∈ B) : α :=
    (Finset.card_pos.mp (by rw [(hQ q (Finset.mem_filter.mp hq).1).1]; decide)).choose
  have hpick (q : Finset α) (hq : q ∈ B) : pick q hq ∈ q := Classical.choose_spec _
  let R := B.attach.image (fun q => pick q.val q.property)
  have hR : R.card ≤ B.card := by simpa [R] using (Finset.card_image_le (s := B.attach) (f := fun q => pick q.val q.property))
  refine ⟨T \ R, (Finset.sdiff_subset).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · intro q hq h
    have hb : q ∈ B := Finset.mem_filter.mpr ⟨hq,h.trans Finset.sdiff_subset⟩
    have hn := (Finset.mem_sdiff.mp (h (hpick q hb))).2
    apply hn
    exact Finset.mem_image.mpr ⟨⟨q,hb⟩,Finset.mem_attach _ _,rfl⟩
  · have hcard : T.card ≤ (T \ R).card + B.card := by
      have hle := Finset.card_le_card (show T ⊆ (T \ R) ∪ R from by
        intro i hi; by_cases hr : i ∈ R <;> simp [hi,hr])
      have hsub := Finset.card_union_le (T \ R) R
      omega
    exact hg.trans (by exact_mod_cast (by omega : (T.card : ℤ) - B.card ≤ (T \ R).card))

theorem fourCard {V : Type} [DecidableEq V] (a b c d : V) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 V)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simp; tauto
  · simp; tauto
  · simp; tauto

theorem graphPart (V : Type) [Fintype V] (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ∃ Q : ℕ, (Q : ℝ) ≤ (2 * (G.edgeSet.ncard : ℝ))^2 ∧
      (G.edgeSet.ncard : ℝ) * p - (Q : ℝ) * p ^ 4 ≤ (H.edgeSet.ncard : ℝ) := by
  classical
  set E := G.edgeFinset with hE
  have hm : G.edgeSet.ncard = E.card := by
    rw [hE, ← Set.ncard_coe_finset, coe_edgeFinset]
  let P : Finset (V × V × V × V) := Finset.univ.filter (fun t => G.Adj t.1 t.2.1 ∧
    G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2)
  let bset : V × V × V × V → Finset (Sym2 V) := fun t =>
    {s(t.1, t.2.1), s(t.2.1, t.2.2.1), s(t.2.2.1, t.2.2.2), s(t.2.2.2, t.1)}
  let Q := P.image bset
  have hQ : ∀ q ∈ Q, q.card = 4 ∧ q ⊆ E := by
    intro q hq
    obtain ⟨⟨a, b, c, d⟩, ht, rfl⟩ := Finset.mem_image.mp hq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ht
    refine ⟨fourCard a b c d h1.ne h2.ne h3.ne h5 h6, ?_⟩
    intro e he
    simp only [bset, Finset.mem_insert, Finset.mem_singleton] at he
    rw [hE, mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  let A : Finset (V × V) := Finset.univ.filter (fun x : V × V => G.Adj x.1 x.2)
  have hA : A.card = 2 * E.card := by
    rw [hE, ← dart_card_eq_twice_card_edges, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun d => ⟨d.toProd, d.adj⟩
        left_inv := fun x => rfl
        right_inv := fun d => rfl }
  have hPA : P.card ≤ (A ×ˢ A).card := by
    apply Finset.card_le_card_of_injOn (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
    · intro t ht
      simp only [P, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
      simp only [A, Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_setOf_eq]
      exact ⟨ht.1, ht.2.2.1⟩
    · intro t _ u _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp_all
  have hQc : (Q.card : ℝ) ≤ (2 * (G.edgeSet.ncard : ℝ))^2 := by
    have : Q.card ≤ (2 * E.card)^2 := by
      calc Q.card ≤ P.card := Finset.card_image_le
        _ ≤ (A ×ˢ A).card := hPA
        _ = (2 * E.card)^2 := by rw [Finset.card_product, hA]; ring
    rw [hm]; exact_mod_cast this
  obtain ⟨S, hSE, hSQ, hSc⟩ := sample E Q hQ p hp0 hp1
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 V))
  have hHe : H.edgeSet = (S : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
    intro he
    have : e ∈ G.edgeSet := by rw [← mem_edgeFinset, ← hE]; exact hSE he
    exact G.not_isDiag_of_mem_edgeSet this
  have hHadj : ∀ v w, H.Adj v w → s(v, w) ∈ S := by
    intro v w h
    have : s(v, w) ∈ H.edgeSet := h
    rw [hHe] at this; exact this
  have hHG : H ≤ G := by
    intro v w h
    have := hSE (hHadj v w h)
    rw [hE, mem_edgeFinset] at this; exact this
  refine ⟨H, hHG, ?_, Q.card, hQc, ?_⟩
  · rintro ⟨f⟩
    have adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → H.Adj (f i) (f j) :=
      fun i j h => f.toHom.map_adj h
    have a01 : (cycleGraph 4).Adj 0 1 := by rw [cycleGraph_adj]; decide
    have a12 : (cycleGraph 4).Adj 1 2 := by rw [cycleGraph_adj]; decide
    have a23 : (cycleGraph 4).Adj 2 3 := by rw [cycleGraph_adj]; decide
    have a30 : (cycleGraph 4).Adj 3 0 := by rw [cycleGraph_adj]; decide
    have n02 : f 0 ≠ f 2 := fun h => absurd (f.injective h) (by decide)
    have n13 : f 1 ≠ f 3 := fun h => absurd (f.injective h) (by decide)
    have hmem : bset (f 0, f 1, f 2, f 3) ∈ Q := by
      apply Finset.mem_image_of_mem
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hHG (adj _ _ a01), hHG (adj _ _ a12), hHG (adj _ _ a23), hHG (adj _ _ a30), n02, n13⟩
    apply hSQ _ hmem
    intro e he
    simp only [bset, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hHadj _ _ (adj _ _ a01)
    · exact hHadj _ _ (adj _ _ a12)
    · exact hHadj _ _ (adj _ _ a23)
    · exact hHadj _ _ (adj _ _ a30)
  · rw [hHe, Set.ncard_coe_finset, hm]; exact hSc

theorem num (m : ℕ) (hm : 0 < m) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ Q : ℝ, Q ≤ (2 * (m:ℝ)) ^ 2 →
      (1/4 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) ≤ (m : ℝ) * p - Q * p ^ 4 := by
  set x : ℝ := (m : ℝ) ^ ((1:ℝ)/3) with hx
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx1 : 1 ≤ x := Real.one_le_rpow hm' (by norm_num)
  have hx3 : x ^ 3 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx2 : (m : ℝ) ^ (2/3 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hxpos : 0 < x := by linarith
  have hx0 : x ≠ 0 := hxpos.ne'
  refine ⟨1 / (2 * x), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · intro Q hQ
    rw [hx2, ← hx3]
    rw [← hx3] at hQ
    have h4 : 0 ≤ (1 / (2*x)) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right hQ h4
    have e1 : (2 * x ^ 3) ^ 2 * (1 / (2 * x)) ^ 4 = x ^ 2 / 4 := by
      rw [div_pow, one_pow, mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
    have e2 : x ^ 3 * (1 / (2 * x)) = x ^ 2 / 2 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]; ring
    rw [e2]; linarith

end AshFull

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro V _ G
  by_cases hm0 : G.edgeSet.ncard = 0
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · rintro ⟨f⟩
      have a01 : (cycleGraph 4).Adj 0 1 := by rw [cycleGraph_adj]; decide
      exact f.toHom.map_adj a01
    · rw [hm0]; simp
  · obtain ⟨p, hp0, hp1, hnum⟩ := AshFull.num _ (Nat.pos_of_ne_zero hm0)
    obtain ⟨H, hHG, hfree, Q, hQ, hH⟩ := AshFull.graphPart V G p hp0 hp1
    exact ⟨H, hHG, hfree, (hnum Q hQ).trans hH⟩
