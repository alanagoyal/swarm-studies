import FormalConjectures.ErdosProblems.«1008»
/-! Edge rounding proof for Erdős 1008. -/
open SimpleGraph Finset
namespace Maple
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

end Maple
open SimpleGraph Finset
namespace MapleS
def I : Finset (Sym2 (Fin 4)) := (cycleGraph 4).edgeFinset
def rot : Fin 8 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,2,3,0],![2,3,0,1],![3,0,1,2],
    ![0,3,2,1],![3,2,1,0],![2,1,0,3],![1,0,3,2]]
theorem rotI : ∀ i, I.image (Sym2.map (rot i)) = I := by decide
theorem rot_inj : Function.Injective rot := by decide
def cycleEdges {V : Type*} [DecidableEq V] (f : Fin 4 → V) : Finset (Sym2 V) := I.image (Sym2.map f)
theorem cycle_rot {V : Type*} [DecidableEq V] (f : Fin 4 → V) (i : Fin 8) :
    cycleEdges (f ∘ rot i) = cycleEdges f := by
  unfold cycleEdges
  calc
    I.image (Sym2.map (f ∘ rot i)) = (I.image (Sym2.map (rot i))).image (Sym2.map f) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro q _
      induction q using Sym2.inductionOn with | _ a b => rfl
    _ = _ := by rw [rotI]
open scoped Classical
variable {V : Type} [Fintype V]
noncomputable def family (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  ((univ : Finset (Fin 4 → V)).filter (fun f => Function.Injective f ∧ cycleEdges f ⊆ G.edgeFinset)).image cycleEdges
lemma mem_family (G : SimpleGraph V) (q : Finset (Sym2 V)) :
    q ∈ family G ↔ ∃ f : Fin 4 → V, Function.Injective f ∧ cycleEdges f ⊆ G.edgeFinset ∧ cycleEdges f = q := by
  simp [family, and_assoc]
lemma family_spec (G : SimpleGraph V) (q : Finset (Sym2 V)) (hq : q ∈ family G) :
    q.card = 4 ∧ q ⊆ G.edgeFinset := by
  obtain ⟨f,hi,hs,rfl⟩ := (mem_family _ _).mp hq
  refine ⟨?_,hs⟩
  rw [cycleEdges,card_image_of_injective _ (Sym2.map.injective hi)]
  decide
lemma family_bound (G : SimpleGraph V) : 8 * (family G).card ≤ (2 * G.edgeFinset.card)^2 := by
  classical
  let Q := ↥(family G)
  have rep (q : Q) := (mem_family G q.val).mp q.property
  let f (q : Q) := (rep q).choose
  have hf (q : Q) : Function.Injective (f q) ∧ cycleEdges (f q) ⊆ G.edgeFinset ∧ cycleEdges (f q) = q.val :=
    (rep q).choose_spec
  let t (x : Q × Fin 8) := f x.1 ∘ rot x.2
  have ht (x : Q × Fin 8) : cycleEdges (t x) = x.1.val := (cycle_rot _ _).trans (hf _).2.2
  have hsub (x : Q × Fin 8) : cycleEdges (t x) ⊆ G.edgeFinset := (ht x) ▸ (family_spec G _ x.1.property).2
  have adj (x : Q × Fin 8) (i j : Fin 4) (h : s(i,j) ∈ I) : G.Adj (t x i) (t x j) := by
    have h' := hsub x (Finset.mem_image.mpr ⟨s(i,j),h,rfl⟩)
    simpa using h'
  let enc (x : Q × Fin 8) : G.Dart × G.Dart :=
    (⟨(t x 0,t x 1),adj x 0 1 (by decide)⟩, ⟨(t x 2,t x 3),adj x 2 3 (by decide)⟩)
  have he : Function.Injective enc := by
    intro x y h
    have h0 := congrArg (fun z : G.Dart × G.Dart => z.1.fst) h
    have h1 := congrArg (fun z : G.Dart × G.Dart => z.1.snd) h
    have h2 := congrArg (fun z : G.Dart × G.Dart => z.2.fst) h
    have h3 := congrArg (fun z : G.Dart × G.Dart => z.2.snd) h
    have ht' : t x = t y := by
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hq : x.1 = y.1 := Subtype.ext ((ht x).symm.trans ((congrArg cycleEdges ht').trans (ht y)))
    apply Prod.ext hq
    apply rot_inj
    funext i
    apply (hf y.1).1
    have := congrFun ht' i
    change f x.1 (rot x.2 i) = f y.1 (rot y.2 i) at this
    rwa [hq] at this
  have hh := Fintype.card_le_of_injective _ he
  simpa [Fintype.card_prod, Q, mul_comm, pow_two, SimpleGraph.dart_card_eq_twice_card_edges] using hh
lemma extract (G : SimpleGraph V) (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hsafe : ∀ q ∈ family G, ¬ q ⊆ S) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ H.edgeSet = (S : Set (Sym2 V)) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ s(x,y) ∈ S
    symm := by
      constructor
      intro x y h
      exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  have hE : H.edgeSet = (S : Set (Sym2 V)) := by
    ext q
    induction q using Sym2.inductionOn with
    | _ x y =>
      change (G.Adj x y ∧ s(x,y) ∈ S) ↔ s(x,y) ∈ S
      exact ⟨And.right, fun h => ⟨by simpa using hS h,h⟩⟩
  refine ⟨H,(by intro x y h; exact h.1),?_,hE⟩
  rintro ⟨g⟩
  have hsub : cycleEdges g ⊆ S := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    induction e using Sym2.inductionOn with
    | _ i j =>
      change Sym2.map g s(i,j) ∈ (S : Set (Sym2 V))
      rw [← hE]
      have ha : (cycleGraph 4).Adj i j := by simpa [I] using he
      simpa using g.toHom.map_adj ha
  exact hsafe _ ((mem_family _ _).mpr ⟨g,g.injective,hsub.trans hS,rfl⟩) hsub

lemma edgeCard (G : SimpleGraph V) : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext q
  simp

theorem strengthened (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ ((3 / 8 : ℝ) * 2^(2/3 : ℝ)) * (G.edgeSet.ncard : ℝ)^(2/3 : ℝ) ≤ H.edgeSet.ncard := by
  classical
  rcases eq_or_ne G.edgeFinset.card 0 with hm0 | hm0
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · rintro ⟨g⟩
      exact (g.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)).elim
    · rw [edgeCard G, hm0]
      norm_num
  let m : ℝ := G.edgeFinset.card
  have hm : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  let t := (2*m) ^ (1/3 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith : 1 ≤ 2*m) (by norm_num)
  have ht0 : 0 < t := by linarith
  have hcube : t^3 = 2*m := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 2*m)]
    norm_num
  have htwo : t^2 = (2*m)^(2/3 : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 2*m)]
    norm_num
  let p : ℝ := 1/t
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith)
  obtain ⟨S,hS,hsafe,hnum⟩ := Maple.sample G.edgeFinset (family G) (family_spec G) p hp0 hp1
  obtain ⟨H,hle,hfree,hE⟩ := extract G S hS hsafe
  refine ⟨H,hle,hfree,?_⟩
  rw [edgeCard G, hE, Set.ncard_coe_finset]
  change ((3/8 : ℝ)*2^(2/3 : ℝ))*m^(2/3 : ℝ) ≤ _
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by linarith : 0 ≤ m), ← htwo]
  apply le_trans _ hnum
  have hc : (8:ℝ)*(family G).card ≤ (2*m)^2 := by dsimp only [m]; exact_mod_cast family_bound G
  have hc' : ((family G).card : ℝ) ≤ m^2/2 := by nlinarith
  calc
    (3/8 : ℝ)*t^2 = m*p - (m^2/2)*p^4 := by
      have hmEq : m = t^3/2 := by linarith
      rw [hmEq]
      dsimp [p]
      field_simp [ne_of_gt ht0]
      <;> ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hc' (by positivity)) _
end MapleS

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  exact ⟨(3/8)*2^(2/3 : ℝ), by positivity, fun _ _ G => MapleS.strengthened G⟩
