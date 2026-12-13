import FormalConjectures.ErdosProblems.«1098»

namespace Submission
open Subgroup Erdos1098
open scoped Pointwise

variable {G : Type*} [Group G]

def NoInf (G : Type*) [Group G] : Prop :=
  ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite

lemma step3_aux (hG : NoInf G) (A : Subgroup G) (hA : A.index ≠ 0)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (t : G) :
    (A ⊓ centralizer {t}).index ≠ 0 := by
  intro h0
  set C := A ⊓ centralizer {t} with hC
  have hrel : C.relIndex A = 0 := by
    have := relIndex_mul_index (H := C) (K := A) inf_le_left
    rw [h0] at this
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hA
  have hinf : Infinite (A ⧸ C.subgroupOf A) := by
    rw [← index_eq_zero_iff_infinite]; exact hrel
  let f : (A ⧸ C.subgroupOf A) → G := fun q => t * ((Quotient.out q : A) : G)
  have key : ∀ q q' : A ⧸ C.subgroupOf A, f q * f q' = f q' * f q → q = q' := by
    intro q q' hqq
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    set a : A := Quotient.out q
    set b : A := Quotient.out q'
    have hqq' : t * (a:G) * (t * b) = t * b * (t * a) := hqq
    have h2 : (a:G) * (t * b) = b * (t * a) := by
      simp only [mul_assoc] at hqq'
      exact mul_left_cancel hqq'
    have hc : (a:G)⁻¹ * b = b * (a:G)⁻¹ := hcomm _ (A.inv_mem a.2) _ b.2
    rw [mem_subgroupOf]
    have hmem : (a:G)⁻¹ * b ∈ centralizer {t} := by
      rw [mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      calc h * ((a:G)⁻¹ * b) = h * (b * (a:G)⁻¹) := by rw [hc]
        _ = (a:G)⁻¹ * ((a:G) * (h * b)) * (a:G)⁻¹ := by group
        _ = (a:G)⁻¹ * (b * (h * a)) * (a:G)⁻¹ := by rw [h2]
        _ = (a:G)⁻¹ * b * h := by group
    exact ⟨by simpa using A.mul_mem (A.inv_mem a.2) b.2, by simpa using hmem⟩
  have hinj : Function.Injective f := by
    intro q q' hq
    apply key
    rw [hq]
  have hcl : (nonCommutingGraph G).IsClique (Set.range f) := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hne
    rw [nonCommutingGraph_adj]
    intro hc
    exact hne (congrArg f (key q q' hc))
  exact Set.infinite_range_of_injective hinj (hG _ hcl)

lemma step3 (hG : NoInf G) (A : Subgroup G) (hA : A.index ≠ 0)
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : (center G).index ≠ 0 := by
  have : A.FiniteIndex := ⟨hA⟩
  have : Finite (G ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
  let D : Subgroup G := ⨅ q : G ⧸ A, (A ⊓ centralizer {(Quotient.out q : G)})
  have hD : D.FiniteIndex :=
    finiteIndex_iInf (fun q => ⟨step3_aux hG A hA hcomm _⟩)
  have hle : D ≤ center G := by
    intro z hz
    rw [mem_center_iff]
    intro g
    have hz' := (Subgroup.mem_iInf.mp hz) (g : G ⧸ A)
    obtain ⟨hzA, hzc⟩ := hz'
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul A g
    set o : G := Quotient.out (g : G ⧸ A)
    have hzo : o * z = z * o := (mem_centralizer_iff.mp hzc) o rfl
    have hg : g = o * (h : G)⁻¹ := by rw [hh]; group
    have hzh : (h:G)⁻¹ * z = z * (h:G)⁻¹ := hcomm _ (A.inv_mem h.2) _ hzA
    rw [hg]
    calc o * (h:G)⁻¹ * z = o * ((h:G)⁻¹ * z) := by group
      _ = o * (z * (h:G)⁻¹) := by rw [hzh]
      _ = (o * z) * (h:G)⁻¹ := by group
      _ = (z * o) * (h:G)⁻¹ := by rw [hzo]
      _ = z * (o * (h:G)⁻¹) := by group
  exact (finiteIndex_of_le hle).index_ne_zero

def fc (G : Type*) [Group G] : Subgroup G where
  carrier := {g | (centralizer ({g} : Set G)).index ≠ 0}
  one_mem' := by
    have : centralizer ({1} : Set G) = ⊤ := by
      ext x; simp [mem_centralizer_iff]
    simp [this]
  mul_mem' := by
    intro a b ha hb
    have hle : centralizer ({a} : Set G) ⊓ centralizer {b} ≤ centralizer {a * b} := by
      intro x ⟨hxa, hxb⟩
      rw [mem_centralizer_iff] at *
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have h1 := hxa a rfl
      have h2 := hxb b rfl
      rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
    have : (centralizer ({a} : Set G) ⊓ centralizer {b}).FiniteIndex := ⟨index_inf_ne_zero ha hb⟩
    exact (finiteIndex_of_le hle).index_ne_zero
  inv_mem' := by
    intro a ha
    have hle : centralizer ({a} : Set G) ≤ centralizer {a⁻¹} := by
      intro x hx
      rw [mem_centralizer_iff] at *
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have h1 := hx a rfl
      calc a⁻¹ * x = a⁻¹ * (x * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * x) * a⁻¹ := by rw [h1]
        _ = x * a⁻¹ := by group
    have : (centralizer ({a} : Set G)).FiniteIndex := ⟨ha⟩
    exact (finiteIndex_of_le hle).index_ne_zero

lemma step1 (hG : NoInf G) : (fc G).index ≠ 0 := by
  classical
  intro h0
  obtain ⟨m, hm⟩ := zorn_subset
    {s : Set G | (nonCommutingGraph G).IsClique s ∧ s ⊆ ((fc G : Set G))ᶜ} (by
      intro c hc hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro x ⟨s1, hs1, hx1⟩ y ⟨s2, hs2, hy2⟩ hxy
        rcases hch.total hs1 hs2 with h | h
        · exact (hc hs2).1 (h hx1) hy2 hxy
        · exact (hc hs1).1 hx1 (h hy2) hxy
      · exact Set.sUnion_subset fun s hs => (hc hs).2)
  obtain ⟨⟨hmc, hmF⟩, hmax⟩ := hm
  have hfin : m.Finite := hG m hmc
  let T := hfin.toFinset
  let H : Option G → Subgroup G := fun o => match o with
    | none => fc G
    | some x => centralizer {x}
  have hcov : ⋃ i ∈ (insert none (T.image some) : Finset (Option G)),
      (1 : G) • (H i : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    simp only [one_smul, Set.mem_iUnion]
    by_cases hgF : g ∈ fc G
    · exact ⟨none, by simp, hgF⟩
    by_cases hgm : g ∈ m
    · refine ⟨some g, by simp [T, hgm], ?_⟩
      show g ∈ centralizer {g}
      rw [mem_centralizer_iff]; intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
    · have hnot : ¬ (nonCommutingGraph G).IsClique (insert g m) := by
        intro hcl
        have := hmax (y := insert g m) ⟨hcl, Set.insert_subset hgF hmF⟩ (Set.subset_insert _ _)
        exact hgm (this (Set.mem_insert _ _))
      rw [SimpleGraph.isClique_insert] at hnot
      push_neg at hnot
      obtain ⟨b, hb, hgb, hadj⟩ := hnot hmc
      rw [nonCommutingGraph_adj, not_not] at hadj
      refine ⟨some b, by simp [T, hb], ?_⟩
      show g ∈ centralizer {b}
      rw [mem_centralizer_iff]; intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh, hadj]
  obtain ⟨k, hk, hkfi⟩ := exists_finiteIndex_of_leftCoset_cover hcov
  rcases k with _ | x
  · exact hkfi.index_ne_zero h0
  · simp only [Finset.mem_insert, Finset.mem_image, T, Set.Finite.mem_toFinset] at hk
    rcases hk with hk | ⟨y, hy, hyx⟩
    · cases hk
    · cases hyx
      exact hmF hy hkfi.index_ne_zero

lemma chain_clique (P : Subgroup G → G → Prop)
    (step : ∀ K y, P K y → ∃ z, z ∈ K ∧ z * y ≠ y * z ∧ P (K ⊓ centralizer {y}) z)
    (K0 : Subgroup G) (y0 : G) (h0 : P K0 y0) :
    ∃ s : Set G, (nonCommutingGraph G).IsClique s ∧ s.Infinite := by
  classical
  let St := {p : Subgroup G × G // P p.1 p.2}
  let nxt : St → St := fun p =>
    ⟨(p.1.1 ⊓ centralizer {p.1.2}, Classical.choose (step _ _ p.2)),
      (Classical.choose_spec (step _ _ p.2)).2.2⟩
  let sq : ℕ → St := fun n => Nat.rec ⟨(K0, y0), h0⟩ (fun _ p => nxt p) n
  let K : ℕ → Subgroup G := fun n => (sq n).1.1
  let y : ℕ → G := fun n => (sq n).1.2
  have hK : ∀ n, K (n+1) = K n ⊓ centralizer {y n} := fun n => rfl
  have hy : ∀ n, y (n+1) ∈ K n := fun n => (Classical.choose_spec (step _ _ (sq n).2)).1
  have hnc : ∀ n, y (n+1) * y n ≠ y n * y (n+1) :=
    fun n => (Classical.choose_spec (step _ _ (sq n).2)).2.1
  have Kanti : ∀ m n, m ≤ n → K n ≤ K m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => rw [hK]; exact inf_le_left.trans ih
  let x : ℕ → G := fun n => Nat.rec 1 (fun k acc => acc * y k) n
  have hx : ∀ n, x (n+1) = x n * y n := fun n => rfl
  have hxc : ∀ n, x n ∈ centralizer (K n : Set G) := by
    intro n
    induction n with
    | zero => exact (centralizer _).one_mem
    | succ n ih =>
      rw [hx]
      refine mul_mem ?_ ?_
      · exact centralizer_le (Kanti n (n+1) (Nat.le_succ n)) ih
      · rw [mem_centralizer_iff]
        intro h hh
        rw [hK] at hh
        have := mem_centralizer_iff.mp hh.2 (y n) rfl
        exact this.symm
  have Q : ∀ n m, n + 1 ≤ m → ∃ b ∈ K (n+1), x (m+1) = x (n+1) * y (n+1) * b := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨1, (K (n+1)).one_mem, by rw [hx, mul_one]⟩
    | succ m hm ih =>
      obtain ⟨b, hb, hxb⟩ := ih
      refine ⟨b * y (m+1), mul_mem hb (Kanti (n+1) m hm (hy m)), ?_⟩
      rw [hx (m+1), hxb, mul_assoc]
  have noncomm : ∀ n m, n < m → x (n+1) * x (m+1) ≠ x (m+1) * x (n+1) := by
    intro n m hnm hXY
    obtain ⟨b, hb, hxb⟩ := Q n m hnm
    rw [hxb, hx n] at hXY
    set a := x n
    set u := y n
    set v := y (n+1)
    have hbK : b ∈ K n := by rw [hK] at hb; exact hb.1
    have hbu : u * b = b * u := by
      rw [hK] at hb; exact mem_centralizer_iff.mp hb.2 u rfl
    have hba : b * a = a * b := mem_centralizer_iff.mp (hxc n) b hbK
    have hva : v * a = a * v := mem_centralizer_iff.mp (hxc n) v (hy n)
    have e : a*u*a*(u*v)*b = a*u*a*(v*u)*b := by
      calc a*u*a*(u*v)*b = (a*u)*(a*u*v*b) := by group
        _ = (a*u*v*b)*(a*u) := hXY
        _ = a*u*v*(b*a)*u := by group
        _ = a*u*v*(a*b)*u := by rw [hba]
        _ = a*u*(v*a)*(b*u) := by group
        _ = a*u*(a*v)*(u*b) := by rw [hva, hbu]
        _ = a*u*a*(v*u)*b := by group
    have e2 := mul_left_cancel (mul_right_cancel e)
    exact hnc n e2.symm
  refine ⟨Set.range (fun n => x (n+1)), ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ hne
    rw [nonCommutingGraph_adj]
    rcases lt_trichotomy n m with h | h | h
    · exact noncomm n m h
    · exact absurd (by rw [h]) hne
    · exact fun e => noncomm m n h e.symm
  · apply Set.infinite_range_of_injective
    intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact noncomm n m h (by simp only at hnm; rw [hnm])
    · exact noncomm m n h (by simp only at hnm; rw [hnm])

theorem center_index_ne_zero (hG : NoInf G) : (center G).index ≠ 0 := by
  intro hZ0
  have hKZ : ∀ K : Subgroup G, (K ⊓ centralizer (K : Set G)).index = 0 := by
    intro K
    by_contra h
    exact step3 hG _ h (fun a ha b hb => mem_centralizer_iff.mp hb.2 a ha.1) hZ0
  have hF := step1 hG
  let P : Subgroup G → G → Prop := fun K y =>
    K.index ≠ 0 ∧ K ≤ fc G ∧ y ∈ fc G ∧ y ∉ centralizer (K : Set G)
  have hstep : ∀ K y, P K y → ∃ z, z ∈ K ∧ z * y ≠ y * z ∧ P (K ⊓ centralizer {y}) z := by
    rintro K y ⟨hKi, hKF, hyF, hyK⟩
    set L := K ⊓ centralizer ({y} : Set G) with hL
    have hLi : L.index ≠ 0 := index_inf_ne_zero hKi hyF
    obtain ⟨a, haK, hay⟩ : ∃ a ∈ K, a * y ≠ y * a := by
      by_contra hcon
      push_neg at hcon
      exact hyK (mem_centralizer_iff.mpr hcon)
    obtain ⟨b, hbK, hbL⟩ : ∃ b ∈ K, b ∉ centralizer (L : Set G) := by
      by_contra hcon
      push_neg at hcon
      have hle : L ≤ K ⊓ centralizer (K : Set G) := by
        intro l hl
        have hlc : l ∈ centralizer (K : Set G) := mem_centralizer_iff.mpr
          (fun h hh => (mem_centralizer_iff.mp (hcon h hh) l hl).symm)
        exact ⟨hl.1, hlc⟩
      have : L.FiniteIndex := ⟨hLi⟩
      exact (finiteIndex_of_le hle).index_ne_zero (hKZ K)
    have fin : ∀ z, z ∈ K → z * y ≠ y * z → z ∉ centralizer (L : Set G) →
        ∃ z, z ∈ K ∧ z * y ≠ y * z ∧ P L z :=
      fun z hz1 hz2 hz3 => ⟨z, hz1, hz2, hLi, inf_le_left.trans hKF, hKF hz1, hz3⟩
    by_cases haL : a ∈ centralizer (L : Set G)
    · by_cases hby : b * y = y * b
      · refine fin (a * b) (mul_mem haK hbK) ?_ ?_
        · intro hc
          apply hay
          have : a * y * b = y * a * b := by
            calc a * y * b = a * (y * b) := by group
              _ = a * (b * y) := by rw [hby]
              _ = a * b * y := by group
              _ = y * (a * b) := hc
              _ = y * a * b := by group
          exact mul_right_cancel this
        · intro hc
          exact hbL ((Subgroup.mul_mem_cancel_left _ haL).mp hc)
      · exact fin b hbK hby hbL
    · exact fin a haK hay haL
  obtain ⟨y0, hy0F, hy0⟩ : ∃ y0 ∈ fc G, y0 ∉ centralizer ((fc G : Subgroup G) : Set G) := by
    by_contra hcon
    push_neg at hcon
    have hle : fc G ≤ fc G ⊓ centralizer ((fc G : Subgroup G) : Set G) :=
      fun y hy => ⟨hy, hcon y hy⟩
    have : (fc G).FiniteIndex := ⟨hF⟩
    exact (finiteIndex_of_le hle).index_ne_zero (hKZ (fc G))
  obtain ⟨s, hs, hinf⟩ := chain_clique P hstep (fc G) y0 ⟨hF, le_rfl, hy0F, hy0⟩
  exact hinf (hG s hs)

end Submission

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  intro G _ hG
  have hZ := Submission.center_index_ne_zero hG
  have : (Subgroup.center G).FiniteIndex := ⟨hZ⟩
  have hcf := Erdos1098.erdos_1098.variants.upper_bound G
  refine ⟨(Subgroup.center G).index, fun s hs => ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (show (Subgroup.center G).index + 1 ≤ s.card by omega)
  exact hcf t ⟨hs.subset (Finset.coe_subset.mpr hts), htc⟩
