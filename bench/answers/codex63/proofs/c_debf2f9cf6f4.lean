import FormalConjectures.ErdosProblems.«1098»
/-! Uniform bounds on pairwise noncommuting elements. -/
open Erdos1098
namespace Proof1098
variable {G : Type*} [Group G]

theorem stop (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (P : Set G → Prop) (h0 : P Set.univ)
    (step : ∀ s, P s → ∃ x ∈ s, P {y | y ∈ s ∧ x * y ≠ y * x}) : False := by
  classical
  choose f hf using fun s : {s // P s} => step s.val s.property
  let nextS (s : {s // P s}) : {s // P s} :=
    ⟨{y | y ∈ s.val ∧ f s * y ≠ y * f s}, (hf s).2⟩
  let u : ℕ → {s // P s} := Nat.rec ⟨Set.univ, h0⟩ (fun _ s => nextS s)
  let a (i : ℕ) := f (u i)
  have sub (i j : ℕ) (hij : i ≤ j) : (u j).val ⊆ (u i).val := by
    induction j, hij using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ j _ ih => exact fun _ hy => ih hy.1
  have lt (i j : ℕ) (hij : i < j) : a i * a j ≠ a j * a i :=
    (sub (i+1) j hij (hf (u j)).1).2
  have ne (i j : ℕ) (hij : i ≠ j) : a i * a j ≠ a j * a i := by
    rcases lt_or_gt_of_ne hij with e | e
    · exact lt i j e
    · exact (lt j i e).symm
  have inj : Function.Injective a := by
    intro i j e
    by_contra hij
    exact ne i j hij (by rw [e])
  apply Set.infinite_range_of_injective inj (h _ ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact ne i j (fun e => hij (congrArg a e))

theorem avoid (D : Finset (Subgroup G)) (hd : ∀ H ∈ D, ¬H.FiniteIndex)
    (L : Set G) (hl : L.Finite) :
    ∃ x : G, ∀ H ∈ D, ∀ l ∈ L, l⁻¹ * x ∉ H := by
  classical
  induction D using Finset.induction_on generalizing L with
  | empty => exact ⟨1, by simp⟩
  | @insert H D _ ih =>
    have hi := hd H (Finset.mem_insert_self _ _)
    have : Infinite (G ⧸ H) := ⟨fun hfin => hi (Subgroup.finiteIndex_iff_finite_quotient.mpr hfin)⟩
    obtain ⟨q, hq⟩ := (hl.image (QuotientGroup.mk (s := H))).exists_notMem
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := ih (fun K hk => hd K (Finset.mem_insert_of_mem hk))
      (L ∪ ⋃ l ∈ L, (fun m => l * b⁻¹ * m) '' L)
      (hl.union (hl.biUnion fun l _ => hl.image _))
    by_cases he : ∃ l ∈ L, l⁻¹ * x ∈ H
    · obtain ⟨l, hl', hxl⟩ := he
      refine ⟨b * (l⁻¹ * x), ?_⟩
      intro K hk m hm
      rcases Finset.mem_insert.mp hk with rfl | hk
      · intro e
        rw [← mul_assoc] at e
        exact hq ⟨m, hm, QuotientGroup.eq.mpr ((K.mul_mem_cancel_right hxl).mp e)⟩
      · have hn := hx K hk (l * b⁻¹ * m)
          (Or.inr (Set.mem_biUnion hl' ⟨m, hm, rfl⟩))
        rwa [show m⁻¹ * (b * (l⁻¹ * x)) = (l * b⁻¹ * m)⁻¹ * x by group]
    · refine ⟨x, ?_⟩
      intro K hk l hll
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact fun e => he ⟨l,hll,e⟩
      · exact hx K hk l (Or.inl hll)

abbrev C (x : G) := Subgroup.centralizer ({x} : Set G)

def F (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (C x).FiniteIndex}
  one_mem' := by
    change (C (1 : G)).FiniteIndex
    apply Subgroup.finiteIndex_of_le (H := ⊤)
    intro y _
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
  mul_mem' := by
    intro a b ha hb
    change (C a).FiniteIndex at ha
    change (C b).FiniteIndex at hb
    change (C (a*b)).FiniteIndex
    apply Subgroup.finiteIndex_of_le (H := C a ⊓ C b)
    intro y hy
    have ea := Subgroup.mem_centralizer_singleton_iff.mp hy.1
    have eb := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by rw [← mul_assoc, ea, mul_assoc, eb, mul_assoc])
  inv_mem' := by
    intro a ha
    change (C a).FiniteIndex at ha
    change (C a⁻¹).FiniteIndex
    apply Subgroup.finiteIndex_of_le (H := C a)
    intro y hy
    have ea : Commute y a := Subgroup.mem_centralizer_singleton_iff.mp hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr ea.inv_right

theorem fiF (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    (F G).FiniteIndex := by
  classical
  by_contra hf
  let P (s : Set G) := ∃ D : Finset (Subgroup G), (∀ H ∈ D, ¬ H.FiniteIndex) ∧
    ∀ x : G, (∀ H ∈ D, x ∉ H) → x ∈ s
  apply stop h P ⟨∅, by simp, fun _ _ => trivial⟩
  rintro s ⟨D, hd, hs⟩
  obtain ⟨x, hx⟩ := avoid (insert (F G) D) (by simpa using And.intro hf hd)
    {1} (Set.finite_singleton _)
  have he : ∀ H ∈ insert (F G) D, x ∉ H := by
    intro H hH
    simpa using hx H hH 1 (Set.mem_singleton _)
  have hcx : ¬ (C x).FiniteIndex := he (F G) (Finset.mem_insert_self _ _)
  refine ⟨x, hs x (fun H hH => he H (Finset.mem_insert_of_mem hH)), insert (C x) D,
    by simpa using And.intro hcx hd, ?_⟩
  intro y hy
  refine ⟨hs y (fun H hH => hy H (Finset.mem_insert_of_mem hH)), fun e => ?_⟩
  exact hy (C x) (Finset.mem_insert_self _ _) (Subgroup.mem_centralizer_singleton_iff.mpr e.symm)

theorem abelian (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  by_contra hn
  have hF := fiF h
  let P (s : Set G) := ∃ t ∈ F G, ∃ K : Subgroup G, K.FiniteIndex ∧ K ≤ F G ∧
    ∀ k ∈ K, t * k ∈ s
  apply stop h P ⟨1, (F G).one_mem, F G, hF, le_rfl, fun _ _ => trivial⟩
  rintro s ⟨t, ht, K, hK, hk, hs⟩
  have hct : (C t).FiniteIndex := ht
  have bad : ¬ ∀ a ∈ K ⊓ C t, ∀ b ∈ K ⊓ C t, a * b = b * a :=
    fun e => hn ⟨K ⊓ C t, inferInstance, e⟩
  push Not at bad
  obtain ⟨a, ha, b, hb, hab⟩ := bad
  have ha' := Subgroup.mem_centralizer_singleton_iff.mp ha.2
  have hb' := Subgroup.mem_centralizer_singleton_iff.mp hb.2
  have hca : (C (t * a)).FiniteIndex := (F G).mul_mem ht (hk ha.1)
  refine ⟨t * a, hs a ha.1, t * b, (F G).mul_mem ht (hk hb.1),
    K ⊓ C (t*a), inferInstance, inf_le_left.trans hk, ?_⟩
  intro k hkm
  refine ⟨by rw [mul_assoc]; exact hs _ (K.mul_mem hb.1 hkm.1), ?_⟩
  intro e
  have ek := Subgroup.mem_centralizer_singleton_iff.mp hkm.2
  rw [← mul_assoc, mul_assoc (t*b) k, ek, ← mul_assoc (t*b)] at e
  have f := mul_right_cancel e
  have swap (u v : G) (hu : u * t = t * u) :
      t * u * (t * v) = t * t * (u * v) := by
    rw [← mul_assoc, mul_assoc t u t, hu, ← mul_assoc t t u, mul_assoc]
  rw [swap a b ha', swap b a hb'] at f
  exact hab (mul_left_cancel f)

theorem allCentralizers (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (A : Subgroup G) (ha : A.FiniteIndex)
    (ab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (x : G) : (C x).FiniteIndex := by
  classical
  let B := (C x).subgroupOf A
  let r : A ⧸ B → A := Function.surjInv QuotientGroup.mk_surjective
  have hr (i : A ⧸ B) : (QuotientGroup.mk (r i) : A ⧸ B) = i :=
    Function.surjInv_eq QuotientGroup.mk_surjective i
  let f (i : A ⧸ B) : G := x * (r i : G)
  have hinj : Function.Injective f := by
    intro i j e
    have he : r i = r j := Subtype.ext (mul_left_cancel e)
    exact (hr i).symm.trans ((congrArg QuotientGroup.mk he).trans (hr j))
  have hf : (nonCommutingGraph G).IsClique (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij e
    apply hij
    apply congrArg f
    refine (hr i).symm.trans (Eq.trans (QuotientGroup.eq.mpr ?_) (hr j))
    apply Subgroup.mem_subgroupOf.mpr
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    let a : G := r i
    let b : G := r j
    change a⁻¹ * b * x = x * (a⁻¹ * b)
    change x * a * (x * b) = x * b * (x * a) at e
    rw [mul_assoc, mul_assoc x b] at e
    have e' := mul_left_cancel e
    have eb : b * a⁻¹ = a⁻¹ * b := ab b (r j).property _ (A.inv_mem (r i).property)
    calc
      a⁻¹ * b * x = a⁻¹ * (b * (x * a)) * a⁻¹ := by group
      _ = a⁻¹ * (a * (x * b)) * a⁻¹ := by rw [e']
      _ = x * (b * a⁻¹) := by group
      _ = x * (a⁻¹ * b) := by rw [eb]
  have hB := (Set.finite_range_iff hinj).mp (h _ hf)
  have hA := Subgroup.finiteIndex_iff_finite_quotient.mp ha
  let t : G ⧸ A → G := Function.surjInv QuotientGroup.mk_surjective
  have ht (i : G ⧸ A) : (QuotientGroup.mk (t i) : G ⧸ A) = i :=
    Function.surjInv_eq QuotientGroup.mk_surjective i
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun p : (G ⧸ A) × (A ⧸ B) =>
    (QuotientGroup.mk (t p.1 * (r p.2 : G)) : G ⧸ C x))
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let i := (QuotientGroup.mk g : G ⧸ A)
  let a : A := ⟨(t i)⁻¹ * g, QuotientGroup.eq.mp (ht i)⟩
  let j := (QuotientGroup.mk a : A ⧸ B)
  refine ⟨(i,j), QuotientGroup.eq.mpr ?_⟩
  have he : (r j)⁻¹ * a ∈ B := QuotientGroup.eq.mp (hr j)
  have he' : (r j : G)⁻¹ * ((t i)⁻¹ * g) ∈ C x := Subgroup.mem_subgroupOf.mp he
  change (t i * (r j : G))⁻¹ * g ∈ C x
  rwa [mul_inv_rev, mul_assoc]

theorem centerFI (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    (Subgroup.center G).FiniteIndex := by
  classical
  obtain ⟨A,ha,ab⟩ := abelian h
  have hA := Subgroup.finiteIndex_iff_finite_quotient.mp ha
  let t : G ⧸ A → G := Function.surjInv QuotientGroup.mk_surjective
  have ht (i : G ⧸ A) : (QuotientGroup.mk (t i) : G ⧸ A) = i :=
    Function.surjInv_eq QuotientGroup.mk_surjective i
  have hi : (⨅ i, C (t i)).FiniteIndex :=
    Subgroup.finiteIndex_iInf (fun i => allCentralizers h A ha ab (t i))
  apply Subgroup.finiteIndex_of_le (H := A ⊓ ⨅ i, C (t i))
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro g
  let i := (QuotientGroup.mk g : G ⧸ A)
  have ea := ab ((t i)⁻¹ * g) (QuotientGroup.eq.mp (ht i)) z hz.1
  have ez : z * t i = t i * z :=
    Subgroup.mem_centralizer_singleton_iff.mp
      (show z ∈ C (t i) from (iInf_le (fun j => C (t j)) i : (⨅ j, C (t j)) ≤ C (t i)) hz.2)
  calc
    g * z = t i * ((t i)⁻¹ * g * z) := by group
    _ = t i * (z * ((t i)⁻¹ * g)) := by rw [ea]
    _ = z * g := by rw [← mul_assoc, ← ez]; group

end Proof1098

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  intro G inst h
  have hc := Proof1098.centerFI h
  refine ⟨(Subgroup.center G).index, ?_⟩
  intro s hs
  have hinj : Set.InjOn (fun g : G => (QuotientGroup.mk g : G ⧸ Subgroup.center G)) s := by
    intro x hx y hy hxy
    by_contra hne
    apply hs hx hy hne
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center G, y = x * z :=
      ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy, by group⟩
    rw [mul_assoc, Subgroup.mem_center_iff.mp hz x, ← mul_assoc]
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  have h1 := Finset.card_le_card_of_injOn _ (t := Finset.univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index] at h1
  exact h1
