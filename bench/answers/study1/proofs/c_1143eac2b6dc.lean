import FormalConjectures.ErdosProblems.«639»

open Finset

namespace Sub639

open Classical

noncomputable section

variable {n : ℕ}

def U (C : Sym2 (Fin n) → Fin 2) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C s(x, y) ∧ C s(y, z) = C s(x, y)

lemma U_symm (C : Sym2 (Fin n) → Fin 2) {x y : Fin n} (h : U C x y) : U C y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, h1, h2, h3, h4⟩
  apply h.2
  refine ⟨z, h2, h1, ?_, ?_⟩
  · rw [h4, Sym2.eq_swap]
  · rw [h3, Sym2.eq_swap]

lemma U_comm (C : Sym2 (Fin n) → Fin 2) (x y : Fin n) : U C x y ↔ U C y x :=
  ⟨U_symm C, U_symm C⟩

lemma U_irr (C : Sym2 (Fin n) → Fin 2) (x : Fin n) : ¬ U C x x := fun h => h.1 rfl

def G (C : Sym2 (Fin n) → Fin 2) : SimpleGraph (Fin n) where
  Adj := U C
  symm := ⟨fun _ _ h => U_symm C h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma G_adj (C : Sym2 (Fin n) → Fin 2) (x y : Fin n) : (G C).Adj x y ↔ U C x y := Iff.rfl

lemma set_eq (C : Sym2 (Fin n) → Fin 2) :
    {e : Sym2 (Fin n) | ¬e.IsDiag ∧
        ∀ x y : Fin n, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e} = (G C).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mk_isDiag_iff, G_adj]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2 x y rfl⟩
    · rintro h
      refine ⟨h.1, fun a b hab => ?_⟩
      rintro ⟨z, hz1, hz2, hz3, hz4⟩
      rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact h.2 ⟨z, hz1, hz2, hz3, hz4⟩
      · subst h1; subst h2; exact h.2 ⟨z, hz2, hz1, hz4, hz3⟩

def A (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) : ℕ :=
  if z ≠ y ∧ z ≠ x ∧ U C x y then 1 else 0

def ind (C : Sym2 (Fin n) → Fin 2) (x : Fin n) (c : Fin 2) (y : Fin n) : ℕ :=
  if y ≠ x ∧ C s(x, y) = c then 1 else 0

def Ang (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) : ℕ :=
  if y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ C s(x, y) ≠ C s(x, z) then 1 else 0

def Apx (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) : ℕ :=
  if y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ U C x y ∧ U C x z ∧ U C y z ∧ C s(x, y) = C s(x, z) then 1 else 0

def H (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) : ℕ := Ang C x y z + Apx C x y z

lemma cyc (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]

/-- Local double-counting inequality on one ordered triple. -/
lemma pointwise (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) :
    A C x y z + A C y z x + A C z x y ≤ H C x y z + H C y z x + H C z x y := by
  unfold A H Ang Apx
  by_cases hxy : x = y
  · subst hxy; simp [U_irr]
  by_cases hyz : y = z
  · subst hyz; simp [U_irr]
  by_cases hxz : x = z
  · subst hxz; simp [U_irr]
  have hyx : y ≠ x := Ne.symm hxy
  have hzy : z ≠ y := Ne.symm hyz
  have hzx : z ≠ x := Ne.symm hxz
  have e1 : s(y, x) = s(x, y) := Sym2.eq_swap
  have e2 : s(z, x) = s(x, z) := Sym2.eq_swap
  have e3 : s(z, y) = s(y, z) := Sym2.eq_swap
  have h1 : U C x y → ¬(C s(x, z) = C s(x, y) ∧ C s(y, z) = C s(x, y)) :=
    fun h h' => h.2 ⟨z, hzx, hzy, h'.1, h'.2⟩
  have h2 : U C x z → ¬(C s(x, y) = C s(x, z) ∧ C s(y, z) = C s(x, z)) :=
    fun h h' => h.2 ⟨y, hyx, hyz, h'.1, by rw [e3]; exact h'.2⟩
  have h3 : U C y z → ¬(C s(x, y) = C s(y, z) ∧ C s(x, z) = C s(y, z)) :=
    fun h h' => h.2 ⟨x, hxy, hxz, by rw [e1]; exact h'.1, by rw [e2]; exact h'.2⟩
  simp only [e1, e2, e3, U_comm C y x, U_comm C z x, U_comm C z y]
  generalize C s(x, y) = a at *
  generalize C s(y, z) = b at *
  generalize C s(x, z) = c at *
  by_cases p : U C x y <;> by_cases q : U C x z <;> by_cases r : U C y z <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

lemma sumA (C : Sym2 (Fin n) → Fin 2) :
    ∑ x, ∑ y, ∑ z, A C x y z = (n - 2) * (2 * (G C).edgeFinset.card) := by
  have h1 : ∀ x y, ∑ z, A C x y z = (n - 2) * (if U C x y then 1 else 0) := by
    intro x y
    unfold A
    by_cases h : U C x y
    · have hxy := h.1
      simp only [h, and_true, if_true, mul_one]
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun z : Fin n => z ≠ y ∧ z ≠ x)) =
          (Finset.univ.erase x).erase y := by
        ext z; simp
      rw [this, Finset.card_erase_of_mem (by simp [Ne.symm hxy]),
        Finset.card_erase_of_mem (by simp)]
      simp
      omega
    · simp [h]
  simp only [h1, ← Finset.mul_sum]
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  rfl

lemma Ang_eq (C : Sym2 (Fin n) → Fin 2) (x y z : Fin n) :
    Ang C x y z = ind C x 0 y * ind C x 1 z + ind C x 1 y * ind C x 0 z := by
  unfold Ang ind
  by_cases hy : y = x
  · simp [hy]
  by_cases hz : z = x
  · simp [hz]
  by_cases hyz : y = z
  · subst hyz
    generalize C s(x, y) = a
    fin_cases a <;> simp [hy]
  · generalize C s(x, y) = a
    generalize C s(x, z) = b
    fin_cases a <;> fin_cases b <;> simp [hy, hz, hyz]

lemma sumAng (C : Sym2 (Fin n) → Fin 2) (x : Fin n) :
    ∑ y, ∑ z, Ang C x y z = 2 * ((∑ w, ind C x 0 w) * (∑ w, ind C x 1 w)) := by
  simp only [Ang_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

lemma ind_sum (C : Sym2 (Fin n) → Fin 2) (x : Fin n) :
    ∑ w, ind C x 0 w + ∑ w, ind C x 1 w = n - 1 := by
  rw [← Finset.sum_add_distrib]
  have : ∀ w, ind C x 0 w + ind C x 1 w = if w ≠ x then 1 else 0 := by
    intro w; unfold ind
    by_cases hw : w = x
    · simp [hw]
    · generalize C s(x, w) = a
      fin_cases a <;> simp [hw]
  simp only [this]
  rw [Finset.sum_boole]
  simp [Finset.filter_ne']

/-- In a triangle of uncovered edges, the apex `x` has exactly the two triangle
neighbours in the apex colour. -/
lemma apex_nbhd (C : Sym2 (Fin n) → Fin 2) {x y z w : Fin n} (hz : z ≠ x) (hyz : y ≠ z)
    (h1 : U C x y) (h2 : U C x z) (h3 : U C y z) (hc : C s(x, y) = C s(x, z))
    (hw : w ≠ x) (hwc : C s(x, w) = C s(x, y)) : w = y ∨ w = z := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hwy, hwz⟩ := hcon
  have f2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
  have a1 : C s(y, w) ≠ C s(x, y) := fun h => h1.2 ⟨w, hw, hwy, hwc, h⟩
  have a2 : C s(z, w) ≠ C s(x, z) := fun h => h2.2 ⟨w, hw, hwz, hwc.trans hc, h⟩
  have a3 : C s(y, z) ≠ C s(x, y) := fun h => h1.2 ⟨z, hz, hyz.symm, hc.symm, h⟩
  have a2' : C s(z, w) ≠ C s(x, y) := by rw [hc]; exact a2
  exact h3.2 ⟨w, hwy, hwz, f2 _ _ _ a1 a3, f2 _ _ _ a2' a3⟩

def ee (a b w : Fin n) : ℕ := (if w = a then 1 else 0) + (if w = b then 1 else 0)

lemma sum_ee (a b : Fin n) : ∑ w, ee a b w = 2 := by
  simp [ee, Finset.sum_add_distrib]

lemma ee_pos {a b w : Fin n} (h : w = a ∨ w = b) : 1 ≤ ee a b w := by
  rcases h with rfl | rfl <;> simp [ee]

lemma ind_le_two (C : Sym2 (Fin n) → Fin 2) {x y z : Fin n} (hz : z ≠ x) (hyz : y ≠ z)
    (h1 : U C x y) (h2 : U C x z) (h3 : U C y z) (hc : C s(x, y) = C s(x, z)) :
    ∑ w, ind C x (C s(x, y)) w ≤ 2 := by
  calc ∑ w, ind C x (C s(x, y)) w ≤ ∑ w, ee y z w := by
        apply Finset.sum_le_sum
        intro w _
        unfold ind
        split_ifs with hcond
        · exact ee_pos (apex_nbhd C hz hyz h1 h2 h3 hc hcond.1 hcond.2)
        · exact Nat.zero_le _
    _ = 2 := sum_ee y z

lemma fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- Per-vertex bound: bichromatic angles at `x` plus apex triangles at `x`. -/
lemma perx (hn : 10 ≤ n) (C : Sym2 (Fin n) → Fin 2) (x : Fin n) :
    ∑ y, ∑ z, H C x y z ≤ 2 * ((n - 1) ^ 2 / 4) := by
  unfold H
  simp only [Finset.sum_add_distrib]
  rw [sumAng]
  have hsum := ind_sum C x
  set R0 := ∑ w, ind C x 0 w with hR0
  set R1 := ∑ w, ind C x 1 w with hR1
  by_cases hex : ∃ y z, y ≠ x ∧ z ≠ x ∧ y ≠ z ∧ U C x y ∧ U C x z ∧ U C y z ∧
      C s(x, y) = C s(x, z)
  · obtain ⟨y0, z0, hy0, hz0, hyz0, h10, h20, h30, hc0⟩ := hex
    have hc2 := ind_le_two C hz0 hyz0 h10 h20 h30 hc0
    have hR : R0 ≤ 2 ∨ R1 ≤ 2 := by
      rcases fin2 (C s(x, y0)) with h | h <;> rw [h] at hc2
      · exact Or.inl hc2
      · exact Or.inr hc2
    have hK : ∑ y, ∑ z, Apx C x y z ≤ 4 := by
      calc ∑ y, ∑ z, Apx C x y z ≤ ∑ y, ∑ z, ee y0 z0 y * ee y0 z0 z := by
            apply Finset.sum_le_sum; intro y _
            apply Finset.sum_le_sum; intro z _
            unfold Apx
            split_ifs with hcond
            · obtain ⟨hy, hz, hyz, h1, h2, h3, hc⟩ := hcond
              have hcol : C s(x, y) = C s(x, y0) := by
                by_contra hne
                have hc2' := ind_le_two C hz hyz h1 h2 h3 hc
                rcases fin2 (C s(x, y)) with ha | ha <;> rcases fin2 (C s(x, y0)) with hb | hb
                · exact hne (ha.trans hb.symm)
                · rw [ha] at hc2'; rw [hb] at hc2; omega
                · rw [ha] at hc2'; rw [hb] at hc2; omega
                · exact hne (ha.trans hb.symm)
              have hyin := apex_nbhd C hz0 hyz0 h10 h20 h30 hc0 hy hcol
              have hzin := apex_nbhd C hz0 hyz0 h10 h20 h30 hc0 hz (hc.symm.trans hcol)
              have := Nat.mul_le_mul (ee_pos hyin) (ee_pos hzin)
              simpa using this
            · exact Nat.zero_le _
        _ = 4 := by
            rw [← Finset.sum_mul_sum, sum_ee]
            norm_num
    have hrb : R0 * R1 ≤ 2 * (n - 1) := by
      rcases hR with h | h
      · calc R0 * R1 ≤ 2 * R1 := Nat.mul_le_mul_right _ h
          _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left _ (by omega)
      · calc R0 * R1 ≤ (n - 1) * 2 := Nat.mul_le_mul (by omega) h
          _ = 2 * (n - 1) := by ring
    have hM : 2 * n ≤ (n - 1) ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      rw [show k + 10 - 1 = k + 9 by omega]
      nlinarith
    have : n - 1 + 1 = n := by omega
    omega
  · have hK : ∑ y, ∑ z, Apx C x y z = 0 := by
      apply Finset.sum_eq_zero; intro y _
      apply Finset.sum_eq_zero; intro z _
      unfold Apx
      rw [if_neg]
      exact fun h => hex ⟨y, z, h⟩
    rw [hK, add_zero]
    have : R0 * R1 ≤ (n - 1) ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by norm_num), ← hsum]
      zify
      nlinarith [sq_nonneg ((R0 : ℤ) - (R1 : ℤ))]
    omega

lemma arith (n e : ℕ) (hn : 10 ≤ n) (h : (n - 2) * e ≤ n * ((n - 1) ^ 2 / 4)) :
    e ≤ n ^ 2 / 4 := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' n
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    subst hm
    rw [show 2 * (k + 5) - 2 = 2 * k + 8 by omega,
      show 2 * (k + 5) - 1 = 2 * k + 9 by omega] at h
    have d1 : (2 * k + 9) ^ 2 / 4 = k ^ 2 + 9 * k + 20 := by
      rw [show (2 * k + 9) ^ 2 = 1 + (k ^ 2 + 9 * k + 20) * 4 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
      norm_num
    have d2 : (2 * (k + 5)) ^ 2 / 4 = (k + 5) ^ 2 := by
      rw [show (2 * (k + 5)) ^ 2 = 0 + (k + 5) ^ 2 * 4 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
      simp
    rw [d1] at h
    rw [d2]
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    subst hm
    rw [show 2 * (k + 5) + 1 - 2 = 2 * k + 9 by omega,
      show 2 * (k + 5) + 1 - 1 = 2 * (k + 5) by omega] at h
    have d1 : (2 * (k + 5)) ^ 2 / 4 = (k + 5) ^ 2 := by
      rw [show (2 * (k + 5)) ^ 2 = 0 + (k + 5) ^ 2 * 4 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
      simp
    have d2 : (2 * (k + 5) + 1) ^ 2 / 4 = k ^ 2 + 11 * k + 30 := by
      rw [show (2 * (k + 5) + 1) ^ 2 = 1 + (k ^ 2 + 11 * k + 30) * 4 by ring,
        Nat.add_mul_div_right _ _ (by norm_num)]
      norm_num
    rw [d1] at h
    rw [d2]
    nlinarith

theorem main (hn : 10 ≤ n) (C : Sym2 (Fin n) → Fin 2) :
    {e : Sym2 (Fin n) | ¬e.IsDiag ∧
        ∀ x y : Fin n, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e}.ncard ≤ n ^ 2 / 4 := by
  rw [set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  apply arith n _ hn
  have hA := sumA C
  have hH : ∑ x, ∑ y, ∑ z, H C x y z ≤ n * (2 * ((n - 1) ^ 2 / 4)) := by
    calc ∑ x, ∑ y, ∑ z, H C x y z ≤ ∑ _x : Fin n, 2 * ((n - 1) ^ 2 / 4) :=
          Finset.sum_le_sum (fun x _ => perx hn C x)
      _ = n * (2 * ((n - 1) ^ 2 / 4)) := by simp
  have eA1 : ∑ x, ∑ y, ∑ z, A C y z x = ∑ x, ∑ y, ∑ z, A C x y z := cyc (A C)
  have eA2 : ∑ x, ∑ y, ∑ z, A C z x y = ∑ x, ∑ y, ∑ z, A C x y z :=
    (cyc (fun a b c => A C c a b)).symm
  have eH1 : ∑ x, ∑ y, ∑ z, H C y z x = ∑ x, ∑ y, ∑ z, H C x y z := cyc (H C)
  have eH2 : ∑ x, ∑ y, ∑ z, H C z x y = ∑ x, ∑ y, ∑ z, H C x y z :=
    (cyc (fun a b c => H C c a b)).symm
  have h3 : 3 * ∑ x, ∑ y, ∑ z, A C x y z ≤ 3 * ∑ x, ∑ y, ∑ z, H C x y z := by
    calc 3 * ∑ x, ∑ y, ∑ z, A C x y z
        = ∑ x, ∑ y, ∑ z, (A C x y z + A C y z x + A C z x y) := by
          simp only [Finset.sum_add_distrib, eA1, eA2]; ring
      _ ≤ ∑ x, ∑ y, ∑ z, (H C x y z + H C y z x + H C z x y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun z _ => pointwise C x y z
      _ = 3 * ∑ x, ∑ y, ∑ z, H C x y z := by
          simp only [Finset.sum_add_distrib, eH1, eH2]; ring
  rw [hA] at h3
  have h4 : 2 * ((n - 2) * (G C).edgeFinset.card) ≤ 2 * (n * ((n - 1) ^ 2 / 4)) := by
    have := Nat.le_of_mul_le_mul_left (h3.trans (Nat.mul_le_mul_left 3 hH)) (by norm_num)
    calc 2 * ((n - 2) * (G C).edgeFinset.card) = (n - 2) * (2 * (G C).edgeFinset.card) := by
          ring
      _ ≤ n * (2 * ((n - 1) ^ 2 / 4)) := this
      _ = 2 * (n * ((n - 1) ^ 2 / 4)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

end

end Sub639

theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  rw [Filter.eventually_atTop]
  exact ⟨10, fun n hn C => Sub639.main hn C⟩
