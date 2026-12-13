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

open SimpleGraph
namespace Birch
private def pair4 (i : Fin 3) : Finset (Sym2 (Fin 4)) :=
  ![{s(0,1),s(2,3)}, {s(0,2),s(1,3)}, {s(0,3),s(1,2)}] i

private def shape (i : Fin 3) := pair4 i ∪ pair4 (i+1)

private theorem shapes_cover :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ i : Fin 3, shape i = {s(a,b),s(b,c),s(c,d),s(d,a)} := by decide

private theorem pair4_inj : Function.Injective pair4 := by
  change ∀ a b : Fin 3, pair4 a = pair4 b → a = b
  decide

private theorem pair4_card : ∀ i, (pair4 i).card = 2 := by decide
private theorem shape_card : ∀ i, (shape i).card = 4 := by decide
private theorem pair4_span : ∀ (i : Fin 3) (v : Fin 4), ∃ e ∈ pair4 i, v ∈ e := by decide

open scoped Classical
private abbrev Four (V : Type*) := {s : Finset V // s.card = 4}

private noncomputable def label {V : Type*} (X : Four V) : Fin 4 ≃ ↥X.val :=
  (Fintype.equivFinOfCardEq (by simpa using X.property)).symm

private noncomputable def vert {V : Type*} (X : Four V) (a : Fin 4) : V := label X a

private theorem vert_inj {V : Type*} (X : Four V) : Function.Injective (vert X) :=
  fun _ _ h => (label X).injective (Subtype.ext h)

private noncomputable def liftE {V : Type*} (X : Four V) : Sym2 (Fin 4) ↪ Sym2 V :=
  ⟨Sym2.map (vert X), Sym2.map.injective (vert_inj X)⟩

private theorem support {V : Type*} (X : Four V) (i : Fin 3) (v : V) :
    v ∈ X.val ↔ ∃ e ∈ (pair4 i).map (liftE X), v ∈ e := by
  classical
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := (label X).surjective ⟨v,hv⟩
    obtain ⟨e, he, hae⟩ := pair4_span i a
    refine ⟨liftE X e,Finset.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
    have hav : vert X a = v := congrArg Subtype.val ha
    exact Sym2.mem_map.mpr ⟨a,hae,hav⟩
  · rintro ⟨e,he,hve⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp he
    change v ∈ Sym2.map (vert X) k at hve
    obtain ⟨a,_,rfl⟩ := Sym2.mem_map.mp hve
    exact (label X a).property

private noncomputable def code {V : Type*} (t : Four V × Fin 3) :=
  (pair4 t.2).map (liftE t.1)

private noncomputable def edges {V : Type*} (t : Four V × Fin 3) :=
  (shape t.2).map (liftE t.1)

private theorem code_inj {V : Type*} : Function.Injective (@code V) := by
  rintro ⟨X,i⟩ ⟨Y,j⟩ h
  have hXY : X = Y := by
    apply Subtype.ext
    ext v
    rw [support X i, support Y j]
    change (∃ e ∈ code (X,i), v ∈ e) ↔ ∃ e ∈ code (Y,j), v ∈ e
    rw [h]
  subst Y
  congr 1
  apply pair4_inj
  exact Finset.map_injective (liftE X) h

private theorem code_sub {V : Type*} (t : Four V × Fin 3) : code t ⊆ edges t := by
  classical
  apply Finset.map_subset_map.mpr
  exact Finset.subset_union_left

private noncomputable def indices {V : Type*} [Fintype V] (E : Finset (Sym2 V)) :
    Finset (Four V × Fin 3) := by
  classical
  exact Finset.univ.filter (fun t => edges t ⊆ E)

theorem shape_count {V : Type*} [Fintype V] (E : Finset (Sym2 V)) :
    (indices E).card ≤ E.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_image_of_injective (indices E) code_inj]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  apply Finset.mem_powersetCard.mpr
  exact ⟨(code_sub t).trans (Finset.mem_filter.mp ht).2, by simp [code,pair4_card]⟩
theorem represent {V : Type*} (f : Fin 4 ↪ V) :
    ∃ t : Four V × Fin 3, edges t = {s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 0)} := by
  classical
  let X : Four V := ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ f.injective]; decide⟩
  let u (a : Fin 4) := (label X).symm ⟨f a, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have hu (a : Fin 4) : vert X (u a) = f a := congrArg Subtype.val ((label X).apply_symm_apply _)
  have hi : Function.Injective u := by
    intro a b h
    exact f.injective (by simpa only [hu] using congrArg (vert X) h)
  obtain ⟨i,h⟩ := shapes_cover (u 0) (u 1) (u 2) (u 3) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  refine ⟨(X,i),?_⟩
  change (shape i).map (liftE X) = _
  rw [h]
  simp [liftE,hu]

theorem forbidden {V : Type*} [Fintype V] (E : Finset (Sym2 V)) :
    ∃ Q : Finset (Finset (Sym2 V)), Q.card ≤ E.card.choose 2 ∧
      (∀ s ∈ Q, s.card = 4 ∧ s ⊆ E) ∧
      ∀ f : Fin 4 ↪ V, {s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 0)} ⊆ E →
        {s(f 0,f 1),s(f 1,f 2),s(f 2,f 3),s(f 3,f 0)} ∈ Q := by
  classical
  refine ⟨(indices E).image edges, (Finset.card_image_le.trans (shape_count E)), ?_, ?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨by simp [edges,shape_card],(Finset.mem_filter.mp ht).2⟩
  · intro f h
    obtain ⟨t,ht⟩ := represent f
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [ht] using h⟩,ht⟩
private theorem setcount {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card] <;> congr 1 <;> ext x <;> simp

theorem graph_sample {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ∃ H ≤ G, (cycleGraph 4).Free H ∧
      (G.edgeSet.ncard : ℝ)*p - (G.edgeSet.ncard.choose 2 : ℝ)*p^4 ≤ H.edgeSet.ncard := by
  classical
  obtain ⟨Q,hcount,hgood,hall⟩ := forbidden G.edgeFinset
  obtain ⟨S,hS,hno,hsize⟩ := Maple.sample G.edgeFinset Q hgood p hp hp'
  have adj {a b : V} (h : s(a,b) ∈ S) : G.Adj a b := by
    have h' := hS h
    simpa only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] using h'
  let H : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ S
    symm := ⟨fun a b h => by simpa only [show s(b,a) = s(a,b) from Sym2.eq_swap] using h⟩
    loopless := ⟨fun a h => G.loopless.irrefl a (adj h)⟩ }
  have hHG : H ≤ G := fun _ _ h => adj h
  have hES : H.edgeFinset = S := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  refine ⟨H,hHG,?_,?_⟩
  · rintro ⟨f⟩
    let g : Fin 4 ↪ V := ⟨f,f.injective⟩
    let C : Finset (Sym2 V) := {s(g 0,g 1),s(g 1,g 2),s(g 2,g 3),s(g 3,g 0)}
    have hCS : C ⊆ S := by
      simp only [C,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 0 1),
        f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 1 2),
        f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 2 3),
        f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 3 0)⟩
    exact hno C (hall g (hCS.trans hS)) hCS
  · rw [setcount G,setcount H,hES]
    have hc : (Q.card : ℝ) ≤ (G.edgeFinset.card.choose 2 : ℝ) := by exact_mod_cast hcount
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (by positivity)) _) hsize

private theorem twice_choose (m : ℕ) : 2 * m.choose 2 ≤ m^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem optimal_sample (V : Type) [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      ((3/8 : ℝ)*(2:ℝ)^(2/3:ℝ))*(G.edgeSet.ncard : ℝ)^(2/3 : ℝ) ≤ H.edgeSet.ncard := by
  let m : ℝ := G.edgeSet.ncard
  by_cases h : G.edgeSet.ncard = 0
  · obtain ⟨H,hle,hfree,_⟩ := graph_sample G 0 le_rfl (by norm_num)
    exact ⟨H,hle,hfree,by simp [h,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]⟩
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (by omega : 1 ≤ G.edgeSet.ncard)
  let r := (2*m)^(1/3:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow (by linarith : 1 ≤ 2*m) (by norm_num)
  have hr0 : 0 < r := by linarith
  have h3 : r^3 = 2*m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 2*m)]
    norm_num
  have h2 : r^2 = (2*m)^(2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 2*m)]
    norm_num
  obtain ⟨H,hHG,hfree,hs⟩ := graph_sample G (1/r) (by positivity) ((div_le_iff₀ hr0).mpr (by linarith))
  refine ⟨H,hHG,hfree,le_trans ?_ hs⟩
  change (3/8:ℝ)*2^(2/3:ℝ)*m^(2/3:ℝ) ≤ m*(1/r) - _*(1/r)^4
  have hc : 2*(G.edgeSet.ncard.choose 2:ℝ) ≤ m^2 := by dsimp [m]; exact_mod_cast twice_choose G.edgeSet.ncard
  calc (3/8:ℝ)*2^(2/3:ℝ)*m^(2/3:ℝ) = (3/8:ℝ)*r^2 := by
         rw [h2, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ m)]
         ring
       _ = m*(1/r) - (m^2/2)*(1/r)^4 := by
         have hm' : m = r^3/2 := by linarith
         rw [hm']
         field_simp [hr0.ne']
         <;> ring
       _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
end Birch

theorem Submission.result : type_of% @Erdos1008.erdos_1008 :=
  ⟨3/8*(2:ℝ)^(2/3:ℝ),by positivity,Birch.optimal_sample⟩
