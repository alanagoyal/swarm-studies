import FormalConjectures.ErdosProblems.«1098»
/-! # Uniform bounds for pairwise noncommuting subsets of a group -/
open Erdos1098
namespace Maple
variable {G : Type*} [Group G]
theorem graphTerminal {α : Type*} (R : SimpleGraph α) (h : ∀ s : Set α, R.IsClique s → s.Finite)
    (P : Finset α → Prop) (h0 : P ∅)
    (hc : ∀ s, P s → R.IsClique (s : Set α)) :
    ∃ s, P s ∧ ∀ t, s ⊂ t → ¬ P t := by
  classical
  by_contra! hn
  let D := {s : Finset α // P s}
  have hnext (s : D) : ∃ t : D, s.1 ⊂ t.1 := by
    obtain ⟨t, hst, ht⟩ := hn s.1 s.2
    exact ⟨⟨t, ht⟩, hst⟩
  choose step hs using hnext
  let f : ℕ → D := Nat.rec ⟨∅, h0⟩ (fun _ s => step s)
  have hm : StrictMono (fun n => (f n).1) := strictMono_nat_of_lt_succ (fun n => hs (f n))
  let U : Set α := ⋃ n : ℕ, ((f n).1 : Set α)
  have hU : R.IsClique U := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact hc _ (f (max i j)).2 (hm.monotone (le_max_left i j) hi)
      (hm.monotone (le_max_right i j) hj) hxy
  have hu := h U hU
  have bound (n : ℕ) : (f n).1.card ≤ hu.toFinset.card := by
    apply Finset.card_le_card
    intro x hx
    exact hu.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨n, hx⟩)
  have inc : StrictMono (fun n => (f n).1.card) :=
    fun _ _ hij => Finset.card_lt_card (hm hij)
  have hlarge := inc.id_le (hu.toFinset.card + 1)
  have hsmall := bound (hu.toFinset.card + 1)
  exact Nat.not_succ_le_self _ (hlarge.trans hsmall)

theorem ramseyFinite {α : Type*} (R : SimpleGraph α)
    (h : ∀ s : Set α, R.IsClique s → s.Finite)
    (h' : ∀ s : Set α, (Rᶜ).IsClique s → s.Finite) : Finite α := by
  classical
  by_contra hn
  letI : Infinite α := ⟨hn⟩
  let D := fun s : Finset α => {x : α | ∀ p ∈ s, R.Adj p x}
  let P := fun s : Finset α => R.IsClique (s : Set α) ∧ (D s).Infinite
  have h0 : P ∅ := by
    refine ⟨by simp, ?_⟩
    simpa [D] using (Set.infinite_univ : (Set.univ : Set α).Infinite)
  obtain ⟨s, ⟨hs, hD⟩, hm⟩ := graphTerminal R h P h0 (fun _ hx => hx.1)
  have hfin (x : α) (hx : x ∈ D s) : ({y ∈ D s | R.Adj x y}).Finite := by
    by_contra hi
    have hout : x ∉ s := fun hin => (show ¬ R.Adj x x by simp) (hx x hin)
    apply hm (insert x s) (Finset.ssubset_insert hout)
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact (hx b hb).symm
      · rcases Finset.mem_insert.mp hb with he | hb'
        · simpa only [he] using hx a ha
        · exact hs ha hb' hab
    · refine Set.Infinite.mono ?_ hi
      intro j hj p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hj.2
      · exact hj.1 p hp
  let P' := fun t : Finset α => (Rᶜ).IsClique (t : Set α) ∧ (t : Set α) ⊆ D s
  obtain ⟨t, ⟨ht, htD⟩, htmax⟩ := graphTerminal Rᶜ h' P'
    ⟨by simp, by simp⟩ (fun _ hx => hx.1)
  let bad := (t : Set α) ∪ ⋃ x ∈ (t : Set α), {y ∈ D s | R.Adj x y}
  have hbad : bad.Finite := t.finite_toSet.union (t.finite_toSet.biUnion (fun x hx => hfin x (htD hx)))
  obtain ⟨z, hz, hzb⟩ := Set.not_subset.mp (fun sub => hD (hbad.subset sub))
  have hzt : z ∉ t := fun hh => hzb (Or.inl hh)
  have hnz (x : α) (hx : x ∈ t) : (Rᶜ).Adj x z :=
    ⟨fun he => hzt (he ▸ hx), fun hadj => hzb (Or.inr (Set.mem_iUnion.mpr
      ⟨x, Set.mem_iUnion.mpr ⟨hx, hz, hadj⟩⟩))⟩
  apply htmax (insert z t) (Finset.ssubset_insert hzt)
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (hnz _ hy).symm
    · rcases Finset.mem_insert.mp hy with he | hy'
      · simpa only [he] using hnz _ hx
      · exact ht hx hy' hxy
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · exact htD hx

theorem centralizerIndex
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) (g : G) :
    (Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  classical
  let C := Subgroup.centralizer ({g} : Set G)
  let Q := G ⧸ C
  let r : Q → G := Quotient.out
  have sect (q : Q) : (QuotientGroup.mk (r q) : Q) = q := Quotient.out_eq q
  have inj : Function.Injective r := fun i j hij =>
    (sect i).symm.trans ((congrArg (fun x : G => (QuotientGroup.mk x : Q)) hij).trans (sect j))
  have incompat (i j : Q) (hne : i ≠ j) (hc : Commute (r i) (r j)) :
      ¬ Commute (g * r i) (g * r j) := by
    intro hh
    let x := r i
    let y := r j
    have heq : x * g * y = y * g * x := by
      suffices he : g * (x * g * y) = g * (y * g * x) by exact mul_left_cancel he
      simpa only [mul_assoc] using hh.eq
    have hcomm : Commute g (x⁻¹ * y) := by
      change g * (x⁻¹ * y) = (x⁻¹ * y) * g
      calc
        g * (x⁻¹ * y) = x⁻¹ * (x * g * y) * x⁻¹ := by
          rw [show x⁻¹ * y = y * x⁻¹ from hc.inv_left.eq]
          group
        _ = x⁻¹ * (y * g * x) * x⁻¹ := by rw [heq]
        _ = (x⁻¹ * y) * g := by group
    have hin : x⁻¹ * y ∈ C := by
      intro z hz
      obtain rfl : z = g := Set.mem_singleton_iff.mp hz
      exact hcomm.eq
    exact hne ((sect i).symm.trans ((QuotientGroup.eq.mpr hin).trans (sect j)))
  let graph : SimpleGraph Q := (nonCommutingGraph G).comap r
  have h₁ (s : Set Q) (hs : graph.IsClique s) : s.Finite := by
    have hh : (nonCommutingGraph G).IsClique (r '' s) := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
      exact hs hi hj (fun e => hij (congrArg r e))
    exact (h _ hh).of_finite_image inj.injOn
  have h₂ (s : Set Q) (hs : (graphᶜ).IsClique s) : s.Finite := by
    let f := fun i : Q => g * r i
    have hfi : Function.Injective f := fun _ _ he => inj (mul_left_cancel he)
    have hh : (nonCommutingGraph G).IsClique (f '' s) := by
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
      have hne := fun (he : i = j) => hij (congrArg f he)
      have hc : ¬¬ (r i * r j = r j * r i) := (hs hi hj hne).2
      exact incompat i j hne (not_not.mp hc)
    exact (h _ hh).of_finite_image hfi.injOn
  letI : Finite Q := ramseyFinite graph h₁ h₂
  exact Subgroup.finiteIndex_of_finite_quotient

theorem setCentralizerIndex
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (s : Finset G) : (Subgroup.centralizer (s : Set G)).FiniteIndex := by
  classical
  let C := fun x : s => Subgroup.centralizer ({(x : G)} : Set G)
  let Q := G ⧸ Subgroup.centralizer (s : Set G)
  letI (x : s) : (C x).FiniteIndex := centralizerIndex h x
  letI (x : s) : Finite (G ⧸ C x) := Subgroup.finite_quotient_of_finiteIndex
  let f (q : Q) (x : s) : G ⧸ C x := QuotientGroup.mk q.out
  have hinj : Function.Injective f := by
    intro i j hij
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    apply QuotientGroup.eq.mpr
    intro x hx
    have he := congrFun hij (⟨x, hx⟩ : s)
    have hmem : i.out⁻¹ * j.out ∈ C ⟨x, hx⟩ := QuotientGroup.eq.mp he
    exact hmem x (Set.mem_singleton x)
  letI : Finite Q := Finite.of_injective f hinj
  exact Subgroup.finiteIndex_of_finite_quotient

theorem abelianCentralizer
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ t : Finset G, ∀ u ∈ Subgroup.centralizer (t : Set G),
      ∀ v ∈ Subgroup.centralizer (t : Set G), Commute u v := by
  classical
  let P := fun s : Finset G => (nonCommutingGraph G).IsClique (s : Set G) ∧
    ∃ a : G, ∀ p ∈ s, ¬ Commute p a
  have h0 : P ∅ := ⟨by simp, 1, by simp⟩
  obtain ⟨s, ⟨hs, a, ha⟩, hterm⟩ := graphTerminal (nonCommutingGraph G) h P h0 (fun _ hx => hx.1)
  refine ⟨insert a s, ?_⟩
  intro u hu v hv
  have cu (p : G) (hp : p ∈ insert a s) : Commute p u := hu p hp
  have cv (p : G) (hp : p ∈ insert a s) : Commute p v := hv p hp
  have hau := cu a (Finset.mem_insert_self _ _)
  have hav := cv a (Finset.mem_insert_self _ _)
  have extend (z : G) (hz : z ∈ Subgroup.centralizer ((insert a s : Finset G) : Set G))
      (p : G) (hp : p ∈ s) : ¬ Commute p (a * z) := by
    have hpz : Commute p z := hz p (Finset.mem_insert_of_mem hp)
    intro hh
    apply ha p hp
    suffices heq : (p * a) * z = (a * p) * z by exact mul_right_cancel heq
    calc
      (p * a) * z = (a * z) * p := (mul_assoc ..).trans hh.eq
      _ = (a * p) * z := by rw [mul_assoc, ← hpz.eq, ← mul_assoc]
  by_contra hnc
  have hout : a * u ∉ s := fun hin => extend u hu _ hin (Commute.refl _)
  apply hterm (insert (a * u) s) (Finset.ssubset_insert hout)
  refine ⟨?_, a * v, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun he => extend u hu y hy (Eq.symm he)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact extend u hu x hx
      · exact hs hx hy hxy
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · intro he
      apply hnc
      have swap (w t : G) (hw : Commute a w) :
          (a * w) * (a * t) = (a * a) * (w * t) := by
        calc
          _ = a * ((w * a) * t) := by simp only [mul_assoc]
          _ = a * ((a * w) * t) := by rw [hw.eq]
          _ = _ := by simp only [mul_assoc]
      exact mul_left_cancel ((swap u v hau).symm.trans (he.eq.trans (swap v u hav)))
    · exact extend v hv p hp

theorem centerFiniteIndex
    (h : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    (Subgroup.center G).FiniteIndex := by
  classical
  obtain ⟨t, ht⟩ := abelianCentralizer h
  let H := Subgroup.centralizer (t : Set G)
  letI : H.FiniteIndex := setCentralizerIndex h t
  letI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (G ⧸ H)
  let reps : Finset G := Finset.univ.image (fun q : G ⧸ H => q.out)
  let K := Subgroup.centralizer ((t ∪ reps : Finset G) : Set G)
  have hK : K ≤ Subgroup.center G := by
    intro k hk
    apply Subgroup.mem_center_iff.mpr
    intro g
    let q : G ⧸ H := QuotientGroup.mk g
    have eqg : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk g := Quotient.out_eq q
    have hrem : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp eqg
    have hkH : k ∈ H := fun p hp => hk p (Finset.mem_union_left _ hp)
    have hrep : q.out ∈ reps  := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
    have hcomm : Commute q.out k := hk _ (Finset.mem_union_right _ hrep)
    have hmul := hcomm.mul_left (ht _ hrem _ hkH)
    have hdecomp : q.out * (q.out⁻¹ * g) = g := by group
    simpa only [hdecomp] using hmul.eq
  letI : K.FiniteIndex := setCentralizerIndex h (t ∪ reps)
  exact Subgroup.finiteIndex_of_le hK

theorem cliqueInj {s : Set G} (hs : (nonCommutingGraph G).IsClique s) :
    Set.InjOn (fun g : G => (QuotientGroup.mk g : G ⧸ Subgroup.center G)) s := by
  intro x hx y hy hxy
  by_contra hne
  apply hs hx hy hne
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center G, y = x * z :=
    ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy, by group⟩
  rw [mul_assoc, Subgroup.mem_center_iff.mp hz x, ← mul_assoc]

theorem centerIff : (∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) ↔
    (Subgroup.center G).FiniteIndex := by
  classical
  refine ⟨centerFiniteIndex, ?_⟩
  intro h s hs
  letI : (Subgroup.center G).FiniteIndex := h
  letI : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  exact Set.Finite.of_finite_image (Set.toFinite _) (cliqueInj hs)

end Maple

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  classical
  intro G inst h
  letI := Maple.centerFiniteIndex h
  letI : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (G ⧸ Subgroup.center G)
  refine ⟨(Subgroup.center G).index, ?_⟩
  intro s hs
  have hcard := Finset.card_le_card_of_injOn (s := s) (t := Finset.univ)
    (fun g : G => (QuotientGroup.mk g : G ⧸ Subgroup.center G))
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) (Maple.cliqueInj hs)
  change s.card ≤ Nat.card (G ⧸ Subgroup.center G)
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hcard
