import FormalConjectures.ErdosProblems.«1008»
open SimpleGraph Finset
namespace Oak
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

theorem arith (m : ℕ) (hm : m ≠ 0) : ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∀ (Qc S : ℝ), Qc ≤ 4 * (m:ℝ)^2 →
    (m:ℝ) * p - Qc * p^4 ≤ S → (1/4 : ℝ) * (m:ℝ) ^ (2/3 : ℝ) ≤ S := by
  set t : ℝ := (m:ℝ) ^ ((1:ℝ)/3) with ht
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have t1 : 1 ≤ t := Real.one_le_rpow hm1 (by norm_num)
  have t3 : t ^ 3 = m := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have t2 : (m:ℝ) ^ (2/3 : ℝ) = t ^ 2 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have tpos : 0 < t := by linarith
  refine ⟨1/(2*t), by positivity, by rw [div_le_one (by positivity)]; linarith, ?_⟩
  intro Qc S hQ h
  rw [t2]
  rw [← t3] at h hQ
  have hp4 : 0 ≤ (1/(2*t))^4 := by positivity
  have := mul_le_mul_of_nonneg_right hQ hp4
  have e1 : t^3 * (1/(2*t)) = t^2/2 := by field_simp
  have e2 : 4 * (t^3)^2 * (1/(2*t))^4 = t^2/4 := by field_simp; ring
  nlinarith

theorem c4free_of {V : Type} (S : Finset (Sym2 V))
    (hS : ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
       s(a,b) ∈ S → s(b,c) ∈ S → s(c,d) ∈ S → s(d,a) ∈ S → False) :
    (cycleGraph 4).Free (fromEdgeSet (S : Set (Sym2 V))) := by
  rintro ⟨f⟩
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → s(f i, f j) ∈ S := by
    intro i j h
    have := f.toHom.map_adj h
    rw [fromEdgeSet_adj] at this
    exact this.1
  have hinj : Function.Injective f := f.injective
  have ne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j h e => h (hinj e)
  exact hS (f 0) (f 1) (f 2) (f 3) (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (hadj _ _ (by simp [cycleGraph_adj])) (hadj _ _ (by simp [cycleGraph_adj]))
    (hadj _ _ (by simp [cycleGraph_adj])) (hadj _ _ (by simp [cycleGraph_adj]; decide))

theorem card4 {V : Type} (a b c d : V) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    ({s(a,b), s(b,c), s(c,d), s(d,a)} : Finset (Sym2 V)).card = 4 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · simp; tauto
  · simp; tauto
  · simp; tauto

theorem graphpart (V : Type) [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
        (1/4 : ℝ) * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hE]
  set E := G.edgeFinset with hEdef
  let f : G.Dart × G.Dart → Finset (Sym2 V) := fun x =>
    {s(x.1.fst, x.1.snd), s(x.1.snd, x.2.fst), s(x.2.fst, x.2.snd), s(x.2.snd, x.1.fst)}
  let Q := ((Finset.univ : Finset (G.Dart × G.Dart)).image f).filter (fun q => q.card = 4 ∧ q ⊆ E)
  have hQ : ∀ q ∈ Q, q.card = 4 ∧ q ⊆ E := fun q hq => (Finset.mem_filter.mp hq).2
  have hQc : (Q.card : ℝ) ≤ 4 * (E.card : ℝ)^2 := by
    have h1 : Q.card ≤ (Finset.univ : Finset (G.Dart × G.Dart)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_prod, dart_card_eq_twice_card_edges] at h1
    have h2 : (Q.card : ℝ) ≤ ((2 * E.card) * (2 * E.card) : ℕ) := by exact_mod_cast h1
    push_cast at h2; nlinarith
  have key : ∀ S ⊆ E, (∀ q ∈ Q, ¬ q ⊆ S) →
      ∃ H ≤ G, (cycleGraph 4).Free H ∧ H.edgeSet.ncard = S.card := by
    intro S hSE hSQ
    refine ⟨fromEdgeSet (S : Set (Sym2 V)), ?_, ?_, ?_⟩
    · intro v w h
      rw [fromEdgeSet_adj] at h
      have := hSE h.1
      rw [hEdef, mem_edgeFinset, mem_edgeSet] at this
      exact this
    · apply c4free_of
      intro a b c d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4
      have adj : ∀ u v : V, s(u,v) ∈ S → G.Adj u v := by
        intro u v h
        have := hSE h
        rw [hEdef, mem_edgeFinset, mem_edgeSet] at this
        exact this
      let x : G.Dart × G.Dart := (⟨(a,b), adj a b e1⟩, ⟨(c,d), adj c d e3⟩)
      have hq : f x ∈ Q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
        · exact card4 a b c d h1 h2 h3 h4 h5 h6
        · intro e he
          apply hSE
          simp only [f, x, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
      apply hSQ _ hq
      intro e he
      simp only [f, x, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · rw [edgeSet_fromEdgeSet]
      have : (S : Set (Sym2 V)) \ Sym2.diagSet = S := by
        ext e
        constructor
        · exact fun h => h.1
        · intro he
          refine ⟨he, fun hd => ?_⟩
          have := hSE he
          rw [hEdef, mem_edgeFinset] at this
          exact G.not_isDiag_of_mem_edgeSet this hd
      rw [this, Set.ncard_coe_finset]
  by_cases hm : E.card = 0
  · obtain ⟨H, hH, hF, hc⟩ := key ∅ (Finset.empty_subset _) (fun q hq h => by
      have h0 := Finset.subset_empty.mp h
      have h4 := (hQ q hq).1
      rw [h0] at h4; simp at h4)
    refine ⟨H, hH, hF, ?_⟩
    rw [hm]; simp [Real.zero_rpow]
  · obtain ⟨p, hp0, hp1, hfin⟩ := arith E.card hm
    obtain ⟨S, hSE, hSQ, hS⟩ := sample E Q hQ p hp0 hp1
    obtain ⟨H, hH, hF, hc⟩ := key S hSE hSQ
    exact ⟨H, hH, hF, by rw [hc]; exact hfin _ _ hQc hS⟩

end Oak

theorem Submission.result : type_of% @Erdos1008.erdos_1008 :=
  ⟨1/4, by norm_num, fun V _ G => Oak.graphpart V G⟩
