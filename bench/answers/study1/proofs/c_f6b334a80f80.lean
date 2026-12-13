import FormalConjectures.ErdosProblems.«818»
/-! # A proof of Erdős 818 by multiplicative energy and adjacent slopes -/
open scoped Pointwise
open Finset

namespace Erdos818.Energy

theorem card_four_le (A : Finset ℤ) :
    A.card ^ 4 ≤ (A * A).card * A.mulEnergy A := by
  calc
    A.card ^ 4 = A.card ^ 2 * A.card ^ 2 := by ring
    _ ≤ _ := le_card_mul_mul_mulEnergy A A

def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

def slopes (A : Finset ℤ) : Finset ℚ := (A ×ˢ A).image slope

def fiber (A : Finset ℤ) (t : ℚ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => slope p = t)

theorem fiber_pos (A : Finset ℤ) {t : ℚ} (ht : t ∈ slopes A) :
    0 < (fiber A t).card := by
  obtain ⟨p, hp, ht⟩ := mem_image.mp ht
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, ht⟩⟩

theorem fiber_le (A : Finset ℤ) (hA : ∀ a ∈ A, a ≠ 0) (t : ℚ) :
    (fiber A t).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    obtain ⟨hpA, hpt⟩ := mem_filter.mp hp
    obtain ⟨hqA, hqt⟩ := mem_filter.mp hq
    have hn : (q.1 : ℚ) ≠ 0 := by exact_mod_cast hA q.1 (mem_product.mp hqA).1
    have hs := hpt.trans hqt.symm
    change (p.2 : ℚ) / (p.1 : ℚ) = (q.2 : ℚ) / (q.1 : ℚ) at hs
    rw [he] at hs
    apply Prod.ext he
    exact_mod_cast (div_left_inj' hn).mp hs

end Erdos818.Energy
namespace Erdos818.Energy

theorem energy_ratio (A : Finset ℤ) (hA : ∀ a ∈ A, a ≠ 0) :
    A.mulEnergy A = ∑ t ∈ slopes A, (fiber A t).card ^ 2 := by
  classical
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun x => x.1.1 * x.2.1 = x.1.2 * x.2.2)
  have hm : Set.MapsTo (fun x : (ℤ × ℤ) × (ℤ × ℤ) => slope x.1) Q (slopes A) := by
    intro x hx
    exact mem_image.mpr ⟨x.1, (mem_product.mp (mem_filter.mp hx).1).1, rfl⟩
  change Q.card = _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro t ht
  rw [pow_two, ← card_product]
  let f := fun x : (ℤ × ℤ) × (ℤ × ℤ) => (x.1, x.2.swap)
  apply card_nbij' f f
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hx
    simp only [Q, mem_coe, mem_filter, mem_product] at hx
    obtain ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩,ht⟩ := hx
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast hA a ha
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hA d hd
    have hcd : slope (d,c) = slope (a,b) := by
      apply (div_eq_div_iff hd' ha').mpr
      exact_mod_cast (show c * a = b * d by simpa [mul_comm] using he)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, ht⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hd,hc⟩, hcd.trans ht⟩⟩
  · rintro ⟨⟨a,b⟩,⟨d,c⟩⟩ hx
    simp only [mem_coe, mem_product, fiber, mem_filter] at hx
    obtain ⟨⟨⟨ha,hb⟩,ht⟩,⟨⟨hd,hc⟩,ht'⟩⟩ := hx
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast hA a ha
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hA d hd
    have hh := (div_eq_div_iff hd' ha').mp (ht'.trans ht.symm)
    have he : c * a = b * d := by exact_mod_cast hh
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩, mem_product.mpr ⟨hc,hd⟩⟩,
       by change a * c = b * d; simpa [mul_comm] using he⟩, ht⟩
  · intro x hx
    rfl
  · intro x hx
    rfl

end Erdos818.Energy
namespace Erdos818.Energy

/-- The slopes whose multiplicity has binary logarithm `j`. -/
def bin {ι : Type*} (T : Finset ι) (r : ι → ℕ) (j : ℕ) : Finset ι :=
  T.filter (fun t => Nat.log 2 (r t) = j)

theorem bin_lower {ι : Type*} {T : Finset ι} {r : ι → ℕ} {j : ℕ} {t : ι}
    (hp : ∀ x ∈ T, 0 < r x) (h : t ∈ bin T r j) : 2 ^ j ≤ r t := by
  obtain ⟨ht, hj⟩ := mem_filter.mp h
  rw [← hj]
  exact Nat.pow_log_le_self _ (hp _ ht).ne'

theorem dyadic_max {ι : Type*} (T : Finset ι) (r : ι → ℕ) (N : ℕ)
    (hr : ∀ t ∈ T, r t ≤ N) :
    ∃ j ∈ range (Nat.log 2 N + 1),
      (∀ i ∈ range (Nat.log 2 N + 1),
        (bin T r i).card * 4 ^ (i+1) ≤ (bin T r j).card * 4 ^ (j+1)) ∧
      ∑ t ∈ T, (r t)^2 ≤
        (Nat.log 2 N + 1) * ((bin T r j).card * 4 ^ (j+1)) := by
  classical
  let I := range (Nat.log 2 N + 1)
  have hI : I.Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image I (fun i => (bin T r i).card * 4^(i+1)) hI
  refine ⟨j, hj, hmax, ?_⟩
  have hmap : ∀ t ∈ T, Nat.log 2 (r t) ∈ I := by
    intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hr t ht)))
  calc
    ∑ t ∈ T, (r t)^2 = ∑ i ∈ I, ∑ t ∈ bin T r i, (r t)^2 :=
      (sum_fiberwise_of_maps_to hmap (fun t => (r t)^2)).symm
    _ ≤ ∑ i ∈ I, (bin T r j).card * 4^(j+1) := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hmax i hi)
      calc
        ∑ t ∈ bin T r i, (r t)^2 ≤ ∑ _t ∈ bin T r i, 4^(i+1) := by
          apply sum_le_sum
          intro t ht
          have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r t)
          rw [(mem_filter.mp ht).2] at h
          calc
            (r t)^2 ≤ (2^(i+1))^2 := Nat.pow_le_pow_left h.le _
            _ = 4^(i+1) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
        _ = _ := by simp
    _ = _ := by simp [I]

end Erdos818.Energy
namespace Erdos818.Energy

theorem dyadic_of_gap {ι : Type*} (T : Finset ι) (r : ι → ℕ) {N S : ℕ}
    (hN : 0 < N) (hNS : N ≤ S) (hr : ∀ t ∈ T, r t ≤ N)
    (gap : ∀ j ∈ range (Nat.log 2 N + 1),
      ((bin T r j).card - 1) * (2 ^ j)^2 ≤ S^2) :
    ∑ t ∈ T, (r t)^2 ≤ (Nat.log 2 N + 1) * (8*S^2) := by
  obtain ⟨j, hj, _, he⟩ := dyadic_max T r N hr
  apply he.trans
  apply Nat.mul_le_mul_left
  let k := (bin T r j).card
  have hm : 2^j ≤ S :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hj))).trans
      ((Nat.pow_log_le_self 2 hN.ne').trans hNS)
  have hb := Nat.pow_le_pow_left hm 2
  have hg := gap j hj
  change (k - 1) * (2 ^ j)^2 ≤ S^2 at hg
  have hk : k ≤ (k - 1) + 1 := by omega
  have hu := Nat.mul_le_mul_right ((2 ^ j)^2) hk
  have hp : 4^(j+1) = 4 * (2 ^ j)^2 := by
    rw [pow_succ, ← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul]
    ring
  change k * 4^(j+1) ≤ 8 * S^2
  rw [hp]
  nlinarith

end Erdos818.Energy
namespace Erdos818.Energy

/-- Supply the consecutive-slope inequality to get the integral form of the
positive-set Solymosi estimate. -/
theorem product_bound_of_slope_gap (A : Finset ℤ) (hA : A.Nonempty)
    (hn : ∀ a ∈ A, a ≠ 0)
    (gap : ∀ (T : Finset ℚ) (m : ℕ), T ⊆ slopes A →
      (∀ t ∈ T, m ≤ (fiber A t).card) →
      (T.card - 1) * m^2 ≤ (A + A).card^2) :
    A.card^4 ≤ (A*A).card * ((Nat.log 2 A.card + 1) * (8*(A+A).card^2)) := by
  have hS : A.card ≤ (A + A).card := by
    obtain ⟨a, ha⟩ := hA
    apply card_le_card_of_injOn (fun b => b + a)
    · exact fun b hb => add_mem_add hb ha
    · exact fun _ _ _ _ h => add_right_cancel h
  apply (card_four_le A).trans
  apply Nat.mul_le_mul_left
  rw [energy_ratio A hn]
  apply dyadic_of_gap (slopes A) (fun t => (fiber A t).card) (card_pos.mpr hA) hS
  · exact fun t _ => fiber_le A hn t
  · intro j hj
    apply gap
    · exact filter_subset _ _
    · exact fun t ht => bin_lower (T := slopes A) (r := fun t => (fiber A t).card)
        (fun x hx => fiber_pos A hx) ht

end Erdos818.Energy

/- Extra points outside the sectors between consecutive positive slopes. -/
open scoped Pointwise

namespace Submission

private def corner {m : ℕ} (r q : ℚ) (l h : Fin m → ℚ)
    (u : Fin m × Fin m) : ℚ × ℚ :=
  if u.2 ≤ u.1 then (l u.1 + l u.1, r*l u.2 + r*l u.2)
  else (h u.1 + h u.1, q*h u.2 + q*h u.2)

private theorem low_corner {m : ℕ} {r q : ℚ} {l h : Fin m → ℚ}
    (hr : 0 < r) (hl : StrictMono l) {u : Fin m × Fin m} (hu : u.2 ≤ u.1) :
    (corner r q l h u).2 ≤ r*(corner r q l h u).1 := by
  simp only [corner, if_pos hu]
  have := mul_le_mul_of_nonneg_left (hl.monotone hu) hr.le
  linarith

private theorem high_corner {m : ℕ} {r q : ℚ} {l h : Fin m → ℚ}
    (hq : 0 < q) (hh : StrictMono h) {u : Fin m × Fin m} (hu : ¬u.2 ≤ u.1) :
    q*(corner r q l h u).1 < (corner r q l h u).2 := by
  simp only [corner, if_neg hu]
  have := mul_lt_mul_of_pos_left (hh (lt_of_not_ge hu)) hq
  linarith

private theorem corner_inj {m : ℕ} {r q : ℚ} {l h : Fin m → ℚ}
    (hr : 0 < r) (hrq : r ≤ q) (hl : StrictMono l) (hh : StrictMono h)
    (hp : ∀ i, 0 < l i) : Function.Injective (corner r q l h) := by
  have hq := lt_of_lt_of_le hr hrq
  have cross : ∀ {u v : Fin m × Fin m}, u.2 ≤ u.1 → ¬v.2 ≤ v.1 →
      corner r q l h u ≠ corner r q l h v := by
    intro u v hu hv eq
    have a := low_corner (q := q) (h := h) hr hl hu
    have b := high_corner (r := r) (l := l) hq hh hv
    rw [← eq] at b
    have x : 0 ≤ (corner r q l h u).1 := by
      simp only [corner, if_pos hu]
      exact add_nonneg (hp _).le (hp _).le
    exact (not_lt_of_ge (a.trans (mul_le_mul_of_nonneg_right hrq x))) b
  intro u v eq
  by_cases hu : u.2 ≤ u.1 <;> by_cases hv : v.2 ≤ v.1
  · simp only [corner, if_pos hu, if_pos hv, Prod.mk.injEq] at eq
    apply Prod.ext
    · exact hl.injective (by linarith [eq.1])
    · apply hl.injective
      exact mul_left_cancel₀ hr.ne' (by linarith [eq.2])
  · exact (cross hu hv eq).elim
  · exact (cross hv hu eq.symm).elim
  · simp only [corner, if_neg hu, if_neg hv, Prod.mk.injEq] at eq
    apply Prod.ext
    · exact hh.injective (by linarith [eq.1])
    · apply hh.injective
      exact mul_left_cancel₀ hq.ne' (by linarith [eq.2])

/-- An injection into the open sector can be extended by m² grid points. -/
theorem sector_completion {m : ℕ} (A : Finset ℚ) (r q : ℚ) (l h : Fin m → ℚ)
    (hr : 0 < r) (hrq : r ≤ q) (hl : StrictMono l) (hh : StrictMono h)
    (hp : ∀ i, 0 < l i)
    (lmem : ∀ i, l i ∈ A ∧ r*l i ∈ A) (hmem : ∀ i, h i ∈ A ∧ q*h i ∈ A)
    {β : Type*} [Fintype β] (f : β → ℚ × ℚ) (hf : Function.Injective f)
    (fmem : ∀ t, (f t).1 ∈ A+A ∧ (f t).2 ∈ A+A)
    (interior : ∀ t, r*(f t).1 < (f t).2 ∧ (f t).2 < q*(f t).1) :
    Fintype.card β + m^2 ≤ (A+A).card^2 := by
  classical
  let F := Sum.elim f (corner r q l h)
  have disj (t : β) (u : Fin m × Fin m) : f t ≠ corner r q l h u := by
    intro eq
    by_cases hu : u.2 ≤ u.1
    · have a := low_corner (q := q) (h := h) hr hl hu
      rw [← eq] at a
      exact (not_lt_of_ge a) (interior t).1
    · have a := high_corner (r := r) (l := l) (hr.trans_le hrq) hh hu
      rw [← eq] at a
      exact (not_lt_of_ge a.le) (interior t).2
  have inj : Function.Injective F := by
    intro x y eq
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (hf eq)
      | inr b => exact (disj a b eq).elim
    | inr a =>
      cases y with
      | inl b => exact (disj b a eq.symm).elim
      | inr b => exact congrArg Sum.inr (corner_inj hr hrq hl hh hp eq)
  have mem : ∀ z, F z ∈ (A+A) ×ˢ (A+A) := by
    intro z
    apply Finset.mem_product.mpr
    cases z with
    | inl t => exact fmem t
    | inr u =>
      dsimp only [F, Sum.elim, corner]
      split
      · exact ⟨Finset.add_mem_add (lmem _).1 (lmem _).1,
               Finset.add_mem_add (lmem _).2 (lmem _).2⟩
      · exact ⟨Finset.add_mem_add (hmem _).1 (hmem _).1,
               Finset.add_mem_add (hmem _).2 (hmem _).2⟩
  let g (z : β ⊕ (Fin m × Fin m)) : ↥((A+A) ×ˢ (A+A)) := ⟨F z, mem z⟩
  have bound := Fintype.card_le_of_injective g
    (fun x y eq => inj (congrArg Subtype.val eq))
  simpa [pow_two] using bound

private def adjacent {k m : ℕ} (r : Fin (k+1) → ℚ) (x : Fin (k+1) → Fin m → ℚ)
    (u : Fin k × Fin m × Fin m) : ℚ × ℚ :=
  (x u.1.castSucc u.2.1 + x u.1.succ u.2.2,
   r u.1.castSucc * x u.1.castSucc u.2.1 + r u.1.succ * x u.1.succ u.2.2)

private theorem adj_sector {k m : ℕ} {r : Fin (k+1) → ℚ} {x : Fin (k+1) → Fin m → ℚ}
    (hr : StrictMono r) (hp : ∀ i j, 0 < x i j) (u : Fin k × Fin m × Fin m) :
    r u.1.castSucc*(adjacent r x u).1 < (adjacent r x u).2 ∧
    (adjacent r x u).2 < r u.1.succ*(adjacent r x u).1 := by
  have lt := hr (Fin.castSucc_lt_succ : u.1.castSucc < u.1.succ)
  have a := mul_lt_mul_of_pos_right lt (hp u.1.castSucc u.2.1)
  have b := mul_lt_mul_of_pos_right lt (hp u.1.succ u.2.2)
  dsimp only [adjacent]
  constructor <;> linarith

private theorem adj_inj {k m : ℕ} {r : Fin (k+1) → ℚ} {x : Fin (k+1) → Fin m → ℚ}
    (hr : StrictMono r) (hx : ∀ i, StrictMono (x i)) (hp : ∀ i j, 0 < x i j) :
    Function.Injective (adjacent r x) := by
  have sep (u v : Fin k × Fin m × Fin m) (huv : u.1 < v.1) :
      adjacent r x u ≠ adjacent r x v := by
    intro eq
    have hj : u.1.succ ≤ v.1.castSucc := huv
    have x0 : 0 ≤ (adjacent r x u).1 := (add_pos (hp _ _) (hp _ _)).le
    have cmp := mul_le_mul_of_nonneg_right (hr.monotone hj) x0
    have a := (adj_sector hr hp u).2
    have b := (adj_sector hr hp v).1
    rw [← eq] at b
    linarith
  intro u v eq
  have ij : u.1 = v.1 := le_antisymm
    (le_of_not_gt (fun lt => sep v u lt eq.symm))
    (le_of_not_gt (fun lt => sep u v lt eq))
  rcases u with ⟨i,a,b⟩
  rcases v with ⟨j,c,d⟩
  change i = j at ij
  subst j
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  dsimp only [adjacent] at h1 h2
  have hz : (r i.succ - r i.castSucc)*(x i.succ b - x i.succ d) = 0 := by
    linear_combination h2 - (r i.castSucc)*h1
  have bd0 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (sub_ne_zero.mpr (hr (Fin.castSucc_lt_succ : i.castSucc < i.succ)).ne'))
  have bd := (hx _).injective bd0
  have ac := (hx i.castSucc).injective (show x i.castSucc a = x i.castSucc c by linarith)
  cases ac
  cases bd
  rfl

/-- For any k+1 selected slopes with m ordered positive grid points each,
the full (k+1)m² fits in the squared sumset. -/
theorem slope_bound {k m : ℕ} (A : Finset ℚ) (r : Fin (k+1) → ℚ)
    (x : Fin (k+1) → Fin m → ℚ) (hr : StrictMono r) (hr0 : 0 < r 0)
    (hx : ∀ i, StrictMono (x i)) (hp : ∀ i j, 0 < x i j)
    (hm : ∀ i j, x i j ∈ A ∧ r i * x i j ∈ A) :
    (k+1)*m^2 ≤ (A+A).card^2 := by
  have bound := sector_completion A (r 0) (r (Fin.last k)) (x 0) (x (Fin.last k))
    hr0 (hr.monotone (Fin.zero_le _)) (hx _) (hx _) (hp _) (hm _) (hm _)
    (adjacent r x) (adj_inj hr hx hp)
    (fun u => ⟨Finset.add_mem_add (hm _ _).1 (hm _ _).1,
               Finset.add_mem_add (hm _ _).2 (hm _ _).2⟩)
    (by
      intro u
      have x0 : 0 ≤ (adjacent r x u).1 := (add_pos (hp _ _) (hp _ _)).le
      obtain ⟨a,b⟩ := adj_sector hr hp u
      exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hr.monotone (Fin.zero_le _)) x0) a,
        lt_of_lt_of_le b (mul_le_mul_of_nonneg_right (hr.monotone (Fin.le_last _)) x0)⟩)
  simpa [Nat.add_mul, pow_two, Nat.mul_assoc] using bound

end Submission

/- Sign reduction and glue for Erdős 818: positive-set bounds imply `erdos_818.variants.solymosi`. -/

open scoped Pointwise

namespace SignReduction

theorem sign_reduction (A : Finset ℤ) :
    ∃ A' : Finset ℤ, (∀ x ∈ A', 0 < x) ∧ A'.card ≤ A.card ∧ A.card ≤ 2 * A'.card + 1 ∧
      (A' + A').card ≤ (A + A).card ∧ (A' * A').card ≤ (A * A).card := by
  classical
  set P := A.filter (fun x => 0 < x) with hP
  set M := A.filter (fun x => x < 0) with hM
  set N := M.image (fun x => -x) with hN
  have hNc : N.card = M.card := Finset.card_image_of_injective _ neg_injective
  have hcount : A.card ≤ P.card + M.card + 1 := by
    have hsub : A ⊆ P ∪ M ∪ {0} := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, P, M]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (P ∪ M) {0}
    have h3 := Finset.card_union_le P M
    simp only [Finset.card_singleton] at h2
    omega
  have hPA : P ⊆ A := Finset.filter_subset _ _
  have hMA : M ⊆ A := Finset.filter_subset _ _
  by_cases hle : M.card ≤ P.card
  · refine ⟨P, ?_, Finset.card_le_card hPA, by omega, ?_, ?_⟩
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · exact Finset.card_le_card (Finset.add_subset_add hPA hPA)
    · exact Finset.card_le_card (Finset.mul_subset_mul hPA hPA)
  · refine ⟨N, ?_, ?_, by omega, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hy).2
      omega
    · rw [hNc]; exact Finset.card_le_card hMA
    · have h1 : N + N = (M + M).image (fun x => -x) := by
        ext z
        simp only [Finset.mem_add, Finset.mem_image, N]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨-a, ⟨a, ha, rfl⟩, -b, ⟨b, hb, rfl⟩, by ring⟩
      rw [h1, Finset.card_image_of_injective _ neg_injective]
      exact Finset.card_le_card (Finset.add_subset_add hMA hMA)
    · have h1 : N * N ⊆ A * A := by
        intro z hz
        simp only [Finset.mem_mul, Finset.mem_image, N] at hz ⊢
        obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := hz
        exact ⟨a, hMA ha, b, hMA hb, by ring⟩
      exact Finset.card_le_card h1

/-- Positive-set version with doubling constant `K` ⇒ the signed `solymosi` variant
with `c = min (c'(3K)/9) (1/16)`. The `1/16` branch covers `|A'| ≤ 1` (then `|A| ≤ 3`). -/
theorem transfer
    (H : ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧ ∀ B : Finset ℤ, (∀ x ∈ B, 0 < x) → 2 ≤ B.card →
      ((B + B).card : ℝ) ≤ K * (B.card : ℝ) →
      c * (B.card : ℝ) ^ 2 / Real.log (B.card : ℝ) ≤ ((B * B).card : ℝ)) :
    type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  obtain ⟨c', hc', H'⟩ := H (3 * K) (by positivity)
  refine ⟨min (c' / 9) (1 / 16), by positivity, fun A hA hs => ?_⟩
  obtain ⟨B, hBpos, hBA, hAB, hadd, hmul⟩ := sign_reduction A
  have hn2 : (2:ℝ) ≤ A.card := by exact_mod_cast hA
  have hlogn : 0 < Real.log (A.card : ℝ) := Real.log_pos (by linarith)
  by_cases hB : 2 ≤ B.card
  · have hm2 : (2:ℝ) ≤ B.card := by exact_mod_cast hB
    have hlogm : 0 < Real.log (B.card : ℝ) := Real.log_pos (by linarith)
    have hlogle : Real.log (B.card : ℝ) ≤ Real.log (A.card : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hBA)
    have hnm : (A.card : ℝ) ≤ 3 * B.card := by
      have : A.card ≤ 3 * B.card := by omega
      exact_mod_cast this
    have hBadd : ((B + B).card : ℝ) ≤ 3 * K * B.card := by
      have : ((B+B).card : ℝ) ≤ (A+A).card := by exact_mod_cast hadd
      nlinarith
    have key := H' B hBpos hB hBadd
    have hmulR : ((B*B).card : ℝ) ≤ (A*A).card := by exact_mod_cast hmul
    calc min (c'/9) (1/16) * (A.card:ℝ)^2 / Real.log A.card
        ≤ (c'/9) * (A.card:ℝ)^2 / Real.log A.card := by
          gcongr; exact min_le_left _ _
      _ ≤ c' * (B.card:ℝ)^2 / Real.log B.card := by
          rw [div_le_div_iff₀ hlogn hlogm]
          have h1 : (A.card:ℝ)^2 ≤ 9 * (B.card:ℝ)^2 := by nlinarith
          have h3 := mul_le_mul_of_nonneg_left hlogle
            (by positivity : (0:ℝ) ≤ c' * (B.card:ℝ)^2)
          have h4 := mul_le_mul_of_nonneg_left h1
            (by positivity : (0:ℝ) ≤ c' / 9 * Real.log B.card)
          nlinarith
      _ ≤ (B*B).card := key
      _ ≤ (A*A).card := hmulR
  · have hn3 : A.card ≤ 3 := by omega
    have hn3R : (A.card:ℝ) ≤ 3 := by exact_mod_cast hn3
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hAA : (1:ℝ) ≤ (A*A).card := by
      have : 0 < (A*A).card := Finset.card_pos.mpr (hne.mul hne)
      exact_mod_cast this
    have hlog2 : Real.log 2 ≤ Real.log (A.card:ℝ) := Real.log_le_log (by norm_num) hn2
    have hl2 := Real.log_two_gt_d9
    calc min (c'/9) (1/16) * (A.card:ℝ)^2 / Real.log A.card
        ≤ (1/16) * (A.card:ℝ)^2 / Real.log A.card := by
          gcongr; exact min_le_right _ _
      _ ≤ 1 := by
          rw [div_le_one hlogn]
          nlinarith
      _ ≤ (A*A).card := hAA

/-- Glue: a K-free Solymosi-type inequality for positive sets (any constant D, natural log). -/
theorem solymosi_form_glue (D : ℝ) (hD : 0 < D)
    (S : ∀ B : Finset ℤ, (∀ x ∈ B, 0 < x) → 2 ≤ B.card →
      (B.card : ℝ) ^ 4 ≤ D * Real.log (B.card : ℝ) * ((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2) :
    type_of% @Erdos818.erdos_818.variants.solymosi := by
  apply transfer
  intro K hK
  refine ⟨1 / (D * K ^ 2), by positivity, fun B hBpos hB hadd => ?_⟩
  have hm2 : (2:ℝ) ≤ B.card := by exact_mod_cast hB
  have hL : 0 < Real.log (B.card : ℝ) := Real.log_pos (by linarith)
  have hS := S B hBpos hB
  set m : ℝ := (B.card : ℝ)
  set L := Real.log m
  set P : ℝ := ((B * B).card : ℝ)
  set T : ℝ := ((B + B).card : ℝ)
  have hT0 : 0 ≤ T := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hT2 : T ^ 2 ≤ K ^ 2 * m ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hT0 hadd 2
  have h1 : D * L * P * T ^ 2 ≤ D * L * P * (K ^ 2 * m ^ 2) :=
    mul_le_mul_of_nonneg_left hT2 (by positivity)
  have hm2pos : 0 < m ^ 2 := by positivity
  have h2 : m ^ 2 ≤ D * K ^ 2 * L * P := by
    have : m ^ 2 * m ^ 2 ≤ (D * K ^ 2 * L * P) * m ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right this hm2pos
  rw [div_le_iff₀ hL]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem natlog_succ_le (n : ℕ) (hn : 2 ≤ n) : ((Nat.log 2 n : ℝ) + 1) ≤ 3 * Real.log n := by
  have hle := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hk : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hR : ((2:ℝ) ^ (Nat.log 2 n)) ≤ n := by exact_mod_cast hle
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow] at hlog
  have hkR : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast hk
  have hl2 := Real.log_two_gt_d9
  nlinarith

/-- Dyadic-pigeonhole form with `⌊log₂ n⌋ + 1` classes and any constant `D`. -/
theorem bitlength_form_glue (D : ℝ) (hD : 0 < D)
    (S : ∀ B : Finset ℤ, (∀ x ∈ B, 0 < x) → 2 ≤ B.card →
      (B.card : ℝ) ^ 4 ≤ D * ((Nat.log 2 B.card : ℝ) + 1) * ((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2) :
    type_of% @Erdos818.erdos_818.variants.solymosi := by
  apply solymosi_form_glue (3 * D) (by positivity)
  intro B hBpos hB
  have h := S B hBpos hB
  have hc := natlog_succ_le B.card hB
  have hP0 : (0:ℝ) ≤ ((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2 := by positivity
  calc (B.card : ℝ) ^ 4 ≤ D * ((Nat.log 2 B.card : ℝ) + 1) * ((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2 := h
    _ = D * ((Nat.log 2 B.card : ℝ) + 1) * (((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2) := by ring
    _ ≤ D * (3 * Real.log B.card) * (((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2) := by gcongr
    _ = 3 * D * Real.log (B.card : ℝ) * ((B * B).card : ℝ) * ((B + B).card : ℝ) ^ 2 := by ring

end SignReduction


theorem Submission.reduction
    (h : type_of% @Erdos818.erdos_818.variants.solymosi) :
    type_of% @Erdos818.erdos_818 := by
  intro K hK
  obtain ⟨c, hc, h⟩ := h K hK
  refine ⟨1, one_pos, c, hc, fun A hA hs => ?_⟩
  simpa [Real.rpow_one] using h A hA hs

/- Bridge between integer ratio fibres and the ordered rational grid. -/
namespace Submission
open Erdos818.Energy

theorem integer_slope_gap (A : Finset ℤ) (hA : ∀ a ∈ A, 0 < a)
    (T : Finset ℚ) (m : ℕ) (hT : T ⊆ slopes A)
    (hm : ∀ t ∈ T, m ≤ (fiber A t).card) :
    (T.card - 1) * m^2 ≤ (A+A).card^2 := by
  classical
  let B : Finset ℚ := A.image (fun a : ℤ => (a : ℚ))
  let X (t : ℚ) := (fiber A t).image (fun p : ℤ × ℤ => (p.1 : ℚ))
  have point {t : ℚ} {p : ℤ × ℤ} (hp : p ∈ fiber A t) :
      p.1 ∈ A ∧ p.2 ∈ A ∧ t * (p.1 : ℚ) = (p.2 : ℚ) := by
    obtain ⟨hpA, hpt⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpA
    have nz : (p.1 : ℚ) ≠ 0 := by exact_mod_cast (hA _ h1).ne'
    exact ⟨h1, h2, ((div_eq_iff nz).mp hpt).symm⟩
  have cardX (t : ℚ) : (X t).card = (fiber A t).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    have e1 : (p.1 : ℚ) = (q.1 : ℚ) := he
    apply Prod.ext
    · exact_mod_cast e1
    · have e2 := (point hp).2.2
      rw [e1, (point hq).2.2] at e2
      exact_mod_cast e2.symm
  have good {t x : ℚ} (h : x ∈ X t) : 0 < x ∧ x ∈ B ∧ t*x ∈ B := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1,h2,e⟩ := point hp
    exact ⟨by exact_mod_cast hA _ h1, Finset.mem_image.mpr ⟨_,h1,rfl⟩,
      Finset.mem_image.mpr ⟨_,h2,e.symm⟩⟩
  have tpos {t : ℚ} (ht : t ∈ T) : 0 < t := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hT ht)
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact div_pos (by exact_mod_cast hA _ h2) (by exact_mod_cast hA _ h1)
  have sumcard : (B+B).card ≤ (A+A).card := by
    apply le_trans _ (Finset.card_image_le (s := A+A) (f := fun a : ℤ => (a : ℚ)))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨a+b, Finset.add_mem_add ha hb, by simp⟩
  cases he : T.card with
  | zero => simp
  | succ k =>
    let r := T.orderEmbOfFin he
    have rt (i : Fin (k+1)) : r i ∈ T := T.orderEmbOfFin_mem he i
    have mle (i : Fin (k+1)) : m ≤ (X (r i)).card := by
      rw [cardX]
      exact hm _ (rt i)
    let f (i : Fin (k+1)) := (X (r i)).orderEmbOfCardLe (mle i)
    have fx (i : Fin (k+1)) (j : Fin m) : f i j ∈ X (r i) :=
      (X (r i)).orderEmbOfCardLe_mem (mle i) j
    have hh := slope_bound B r (fun i j => f i j) r.strictMono (tpos (rt 0))
      (fun i => (f i).strictMono) (fun i j => (good (fx i j)).1)
      (fun i j => (good (fx i j)).2)
    exact (Nat.mul_le_mul_right (m^2) (by omega : k + 1 - 1 ≤ k+1)).trans
      (hh.trans (Nat.pow_le_pow_left sumcard 2))
end Submission

namespace Submission
open Erdos818.Energy
theorem positive_bitlength (B : Finset ℤ) (hBpos : ∀ x ∈ B, 0 < x) (hB : 2 ≤ B.card) :
    (B.card : ℝ)^4 ≤ 8 * ((Nat.log 2 B.card : ℝ) + 1) * ((B*B).card : ℝ) * ((B+B).card : ℝ)^2 := by
  have hn := product_bound_of_slope_gap B (Finset.card_pos.mp (by omega))
    (fun x hx => (hBpos x hx).ne') (integer_slope_gap B hBpos)
  have h : (B.card : ℝ)^4 ≤ ((B*B).card : ℝ) *
      (((Nat.log 2 B.card : ℝ) + 1) * (8 * ((B+B).card : ℝ)^2)) := by exact_mod_cast hn
  exact h.trans_eq (by ring)

end Submission

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  exact Submission.reduction (SignReduction.bitlength_form_glue 8 (by norm_num) Submission.positive_bitlength)
