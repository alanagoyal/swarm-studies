import FormalConjectures.ErdosProblems.«948»

/-!
# Proof of Erdős Problem 948

For any function `f : ℕ → ℕ` and `k > 0`, we construct a `k`-colouring of `ℤ`
such that every strictly increasing sequence `a : ℕ → ℤ` with `a n < f n` for
infinitely many `n` has finite nonempty subset sums hitting all `k` colours.
-/

open Finset

namespace Erdos948Proof

/-- The 2-adic valuation of a natural number (with `v2 0 = 0`). -/
def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

lemma v2_pow_dvd (n : ℕ) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact dvd_zero _
    | succ m =>
      unfold v2
      split_ifs with h
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
        have hdvd := ih ((m + 1) / 2) hlt
        have heq : 2 * ((m + 1) / 2) = m + 1 := by omega
        have hmul : 2 * 2 ^ v2 ((m + 1) / 2) ∣ 2 * ((m + 1) / 2) := mul_dvd_mul_left 2 hdvd
        rw [heq] at hmul
        rw [pow_add, pow_one]
        exact hmul
      · simp

lemma not_pow_succ_v2_dvd {n : ℕ} (hn : 0 < n) : ¬ 2 ^ (v2 n + 1) ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold v2
      split_ifs with h
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
        have hpos : 0 < (m + 1) / 2 := by omega
        have hndvd := ih ((m + 1) / 2) hlt hpos
        intro hd
        apply hndvd
        have heq : 2 * ((m + 1) / 2) = m + 1 := by omega
        have hpow : 2 ^ (1 + v2 ((m + 1) / 2) + 1) = 2 * 2 ^ (v2 ((m + 1) / 2) + 1) := by
          rw [add_assoc, pow_add, pow_one]
        have hd' : 2 * 2 ^ (v2 ((m + 1) / 2) + 1) ∣ 2 * ((m + 1) / 2) := by
          rw [heq, ← hpow]
          exact hd
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hd'
      · simp only [zero_add, pow_one]
        intro hd
        omega

lemma le_v2_of_pow_dvd {n m : ℕ} (hn : 0 < n) (hd : 2 ^ m ∣ n) : m ≤ v2 n := by
  by_contra h
  have hle : v2 n + 1 ≤ m := by omega
  have hd1 : 2 ^ (v2 n + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hle
  exact not_pow_succ_v2_dvd hn (dvd_trans hd1 hd)

lemma v2_add_of_pow_dvd {y Z M : ℕ} (hy : 0 < y) (hM : v2 y < M) (hZ : 2 ^ M ∣ Z) :
    v2 (y + Z) = v2 y := by
  have hle : v2 y ≤ v2 (y + Z) := by
    apply le_v2_of_pow_dvd (by omega)
    exact dvd_add (v2_pow_dvd y) (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hZ)
  have hge : ¬ v2 y + 1 ≤ v2 (y + Z) := by
    intro h
    have hd_sum : 2 ^ (v2 y + 1) ∣ y + Z := dvd_trans (Nat.pow_dvd_pow 2 h) (v2_pow_dvd (y + Z))
    have hd_Z : 2 ^ (v2 y + 1) ∣ Z := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hZ
    have hd_y : 2 ^ (v2 y + 1) ∣ y := (Nat.dvd_add_left hd_Z).mp hd_sum
    exact not_pow_succ_v2_dvd hy hd_y
  omega

lemma mod_pow_pos {x M : ℕ} (hx : 0 < x) (hM : v2 x < M) : 0 < x % 2 ^ M := by
  by_contra h
  have h0 : x % 2 ^ M = 0 := by omega
  have hd : 2 ^ M ∣ x := Nat.dvd_of_mod_eq_zero h0
  have := le_v2_of_pow_dvd hx hd
  omega

lemma next_lt {g : ℕ → ℕ} (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x) :
    (x / 2 ^ g (v2 x)) * 2 ^ g (v2 x) < x := by
  have hmod := mod_pow_pos hx (hg (v2 x))
  have hdm := Nat.div_add_mod x (2 ^ g (v2 x))
  rw [mul_comm] at hdm
  omega

/-- Number of `g`-separated binary clusters of a natural number. -/
def r (g : ℕ → ℕ) (hg : ∀ m, m < g m) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + r g hg (((n + 1) / 2 ^ g (v2 (n + 1))) * 2 ^ g (v2 (n + 1)))
termination_by n => n
decreasing_by
  exact next_lt hg (Nat.succ_pos n)

lemma r_pos_eq (g : ℕ → ℕ) (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x) :
    r g hg x = 1 + r g hg ((x / 2 ^ g (v2 x)) * 2 ^ g (v2 x)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  rw [r]

lemma r_pos_ge_one (g : ℕ → ℕ) (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x) : 1 ≤ r g hg x := by
  rw [r_pos_eq g hg hx]
  omega

lemma r_eq_one_of_lt (g : ℕ → ℕ) (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x)
    (hlt : x < 2 ^ g (v2 x)) : r g hg x = 1 := by
  rw [r_pos_eq g hg hx, Nat.div_eq_of_lt hlt]
  simp [r]

lemma lt_pow_of_r_eq_one (g : ℕ → ℕ) (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x)
    (hr : r g hg x = 1) : x < 2 ^ g (v2 x) := by
  by_contra h
  have hle : 2 ^ g (v2 x) ≤ x := by omega
  have hdiv : 0 < x / 2 ^ g (v2 x) := Nat.div_pos hle (by positivity)
  have hnext : 0 < (x / 2 ^ g (v2 x)) * 2 ^ g (v2 x) := by positivity
  have hge := r_pos_ge_one g hg hnext
  rw [r_pos_eq g hg hx] at hr
  omega

lemma pow_le_of_r_ne_one (g : ℕ → ℕ) (hg : ∀ m, m < g m) {x : ℕ} (hx : 0 < x)
    (hr : r g hg x ≠ 1) : 2 ^ g (v2 x) ≤ x := by
  by_contra h
  exact hr (r_eq_one_of_lt g hg hx (by omega))

lemma r_add (g : ℕ → ℕ) (hg : ∀ m, m < g m) {y Z : ℕ} (hy : 0 < y)
    (hy_lt : y < 2 ^ g (v2 y)) (hZ : 2 ^ g (v2 y) ∣ Z) :
    r g hg (y + Z) = 1 + r g hg Z := by
  have hv : v2 (y + Z) = v2 y := v2_add_of_pow_dvd hy (hg (v2 y)) hZ
  rw [r_pos_eq g hg (by omega), hv]
  obtain ⟨q, rfl⟩ := hZ
  have hdiv : (y + 2 ^ g (v2 y) * q) / 2 ^ g (v2 y) = q := by
    rw [add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hy_lt, add_zero]
  rw [hdiv, mul_comm]

def F (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), f i

lemma F_mono (f : ℕ → ℕ) : Monotone (F f) := by
  intro a b hab
  unfold F
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma le_F (f : ℕ → ℕ) (n : ℕ) : f n ≤ F f n := by
  unfold F
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

def g (f : ℕ → ℕ) (m : ℕ) : ℕ := m + 1 + F f (2 ^ (m + 2))

lemma lt_g (f : ℕ → ℕ) (m : ℕ) : m < g f m := by
  unfold g
  omega

lemma g_mono (f : ℕ → ℕ) : Monotone (g f) := by
  intro a b hab
  unfold g
  have h1 : 2 ^ (a + 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := F_mono f h1
  omega

lemma strictMono_eventually_pos {a : ℕ → ℤ} (ha : StrictMono a) :
    ∃ n0 : ℕ, ∀ n ≥ n0, 0 < a n := by
  have hstep : ∀ n : ℕ, a 0 + (n : ℤ) ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hlt : a k < a (k + 1) := ha (Nat.lt_succ_self k)
      push_cast
      omega
  refine ⟨(a 0).natAbs + 1, fun n hn => ?_⟩
  have := hstep n
  omega

lemma sum_toNat_pos {a : ℕ → ℤ} {S : Finset ℕ} (hS : S.Nonempty)
    (hpos : ∀ i ∈ S, 0 < a i) :
    0 < ∑ i ∈ S, a i ∧ (∑ i ∈ S, a i).toNat = ∑ i ∈ S, (a i).toNat := by
  have hsum_pos : 0 < ∑ i ∈ S, a i := Finset.sum_pos hpos hS
  refine ⟨hsum_pos, ?_⟩
  have hcast : ((∑ i ∈ S, (a i).toNat : ℕ) : ℤ) = ∑ i ∈ S, a i := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Int.toNat_of_nonneg (le_of_lt (hpos i hi))
  omega

lemma dvd_of_add_mod_eq {a b d : ℕ} (hd : 0 < d) (h : (a + b) % d = a % d) : d ∣ b := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (a % d + b % d) % d = a % d := by
    rw [← Nat.add_mod, h]
  have ha : a % d < d := Nat.mod_lt a hd
  have hb : b % d < d := Nat.mod_lt b hd
  by_cases hlt : a % d + b % d < d
  · rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  · have hsub : (a % d + b % d) % d = a % d + b % d - d := by
      have : a % d + b % d - d < d := by omega
      rw [← Nat.mod_eq_of_lt this]
      have heq : a % d + b % d = (a % d + b % d - d) + d := by omega
      conv_lhs => rw [heq]
      exact Nat.add_mod_right _ _
    rw [hsub] at h1
    omega

lemma exists_r_eq_one_block (f : ℕ → ℕ) {a : ℕ → ℤ} (ha : StrictMono a)
    (hinf : {n | a n < f n}.Infinite) {n0 : ℕ} (hn0 : ∀ n ≥ n0, 0 < a n)
    (N0 K : ℕ) (hN0 : n0 ≤ N0) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, N0 ≤ i) ∧
      2 ^ K ∣ (∑ i ∈ S, a i).toNat ∧ r (g f) (lt_g f) (∑ i ∈ S, a i).toNat = 1 := by
  by_contra hno
  push Not at hno
  have hsub : {n | a n < f n} ⊆ (Finset.range (max (2 * N0) (N0 + 2 ^ K)) : Set ℕ) := by
    intro n hn
    change a n < f n at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hn_ge : max (2 * N0) (N0 + 2 ^ K) ≤ n := by omega
    have hn_2N0 : 2 * N0 ≤ n := le_trans (le_max_left _ _) hn_ge
    have hn_K : N0 + 2 ^ K ≤ n := le_trans (le_max_right _ _) hn_ge
    let m := Nat.log 2 (n - N0)
    have hsub_pos : n - N0 ≠ 0 := by
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      omega
    have hm_le : 2 ^ m ≤ n - N0 := Nat.pow_log_le_self 2 hsub_pos
    have hm_lt : n - N0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n - N0)
    have hK_le : K ≤ m := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hn_lt : n < 2 ^ (m + 2) := by
      have h1 : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
    let s : Fin (2 ^ m + 1) → ℕ := fun u =>
      ∑ j ∈ Finset.range u.val, (a (N0 + j)).toNat
    let φ : Fin (2 ^ m + 1) → Fin (2 ^ m) := fun u =>
      ⟨s u % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    have hcard : Fintype.card (Fin (2 ^ m)) < Fintype.card (Fin (2 ^ m + 1)) := by
      simp
    obtain ⟨u, v, huv, hφ⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
    have hmod_eq : s u % 2 ^ m = s v % 2 ^ m := congrArg Fin.val hφ
    have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    obtain ⟨u', v', huv_lt, hmod'⟩ :
        ∃ u' v' : Fin (2 ^ m + 1), u'.val < v'.val ∧ s u' % 2 ^ m = s v' % 2 ^ m := by
      rcases lt_or_gt_of_ne huv_val with h | h
      · exact ⟨u, v, h, hmod_eq⟩
      · exact ⟨v, u, h, hmod_eq.symm⟩
    let S : Finset ℕ := (Finset.Ico u'.val v'.val).image (fun j => N0 + j)
    have hS_ne : S.Nonempty := by
      refine ⟨N0 + u'.val, Finset.mem_image.mpr ⟨u'.val, Finset.mem_Ico.mpr ⟨le_refl _, huv_lt⟩, rfl⟩⟩
    have hS_ge : ∀ i ∈ S, N0 ≤ i := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      omega
    have hS_lt : ∀ i ∈ S, i < n := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have hjv : j < v'.val := (Finset.mem_Ico.mp hj).2
      have hv_le : v'.val ≤ 2 ^ m := by omega
      omega
    have hS_pos : ∀ i ∈ S, 0 < a i := fun i hi => hn0 i (le_trans hN0 (hS_ge i hi))
    have htoNat := (sum_toNat_pos hS_ne hS_pos).2
    have hsum_pos := (sum_toNat_pos hS_ne hS_pos).1
    let y : ℕ := (∑ i ∈ S, a i).toNat
    have hy_pos : 0 < y := by omega
    have hy_eq : y = ∑ j ∈ Finset.Ico u'.val v'.val, (a (N0 + j)).toNat := by
      dsimp only [y]
      rw [htoNat]
      refine Finset.sum_image ?_
      intro x _ z _ hxz
      dsimp only at hxz
      omega
    have hs_split : s u' + y = s v' := by
      dsimp only [s]
      rw [hy_eq]
      have hdisj : Disjoint (Finset.range u'.val) (Finset.Ico u'.val v'.val) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      have hunion : Finset.range u'.val ∪ Finset.Ico u'.val v'.val = Finset.range v'.val := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    have hdvd_m : 2 ^ m ∣ y := by
      apply dvd_of_add_mod_eq (by positivity)
      rw [hs_split, hmod']
    have hdvd_K : 2 ^ K ∣ y := dvd_trans (Nat.pow_dvd_pow 2 hK_le) hdvd_m
    have hr_ne : r (g f) (lt_g f) y ≠ 1 := hno S hS_ne hS_ge hdvd_K
    have hpow_le : 2 ^ g f (v2 y) ≤ y := pow_le_of_r_ne_one (g f) (lt_g f) hy_pos hr_ne
    have hm_le_v2 : m ≤ v2 y := le_v2_of_pow_dvd hy_pos hdvd_m
    have hg_le : g f m ≤ g f (v2 y) := g_mono f hm_le_v2
    have h2g_le : 2 ^ g f m ≤ y := le_trans (Nat.pow_le_pow_right (by norm_num) hg_le) hpow_le
    have hy_le : y ≤ 2 ^ m * (a n).toNat := by
      rw [hy_eq]
      have hterm : ∀ j ∈ Finset.Ico u'.val v'.val, (a (N0 + j)).toNat ≤ (a n).toNat := by
        intro j hj
        have hlt_n : N0 + j < n := hS_lt (N0 + j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have ha_lt : a (N0 + j) < a n := ha hlt_n
        omega
      calc ∑ j ∈ Finset.Ico u'.val v'.val, (a (N0 + j)).toNat
          ≤ ∑ _j ∈ Finset.Ico u'.val v'.val, (a n).toNat := Finset.sum_le_sum hterm
        _ = (Finset.Ico u'.val v'.val).card * (a n).toNat := by simp
        _ ≤ 2 ^ m * (a n).toNat := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Ico]
            omega
    have h2g_split : 2 ^ g f m = 2 ^ m * 2 ^ (1 + F f (2 ^ (m + 2))) := by
      unfold g
      rw [add_assoc, pow_add]
    have hcancel : 2 ^ (1 + F f (2 ^ (m + 2))) ≤ (a n).toNat := by
      have hmul : 2 ^ m * 2 ^ (1 + F f (2 ^ (m + 2))) ≤ 2 ^ m * (a n).toNat := by
        rw [← h2g_split]
        exact le_trans h2g_le hy_le
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hfn_lt : f n < (a n).toNat := by
      have h1 : f n ≤ F f n := le_F f n
      have h2 : F f n ≤ F f (2 ^ (m + 2)) := F_mono f (le_of_lt hn_lt)
      have h3 : F f (2 ^ (m + 2)) < 2 ^ (1 + F f (2 ^ (m + 2))) := by
        have := Nat.lt_two_pow_self (n := 1 + F f (2 ^ (m + 2)))
        omega
      omega
    have han_pos : 0 < a n := hn0 n (by omega)
    omega
  exact hinf ((Finset.finite_toSet _).subset hsub)

lemma exists_r_eq_succ (f : ℕ → ℕ) {a : ℕ → ℤ} (ha : StrictMono a)
    (hinf : {n | a n < f n}.Infinite) {n0 : ℕ} (hn0 : ∀ n ≥ n0, 0 < a n) :
    ∀ t N0 K : ℕ, n0 ≤ N0 →
      ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, N0 ≤ i) ∧
        2 ^ K ∣ (∑ i ∈ S, a i).toNat ∧ r (g f) (lt_g f) (∑ i ∈ S, a i).toNat = t + 1 := by
  intro t
  induction t with
  | zero =>
    intro N0 K hN0
    exact exists_r_eq_one_block f ha hinf hn0 N0 K hN0
  | succ t ih =>
    intro N0 K hN0
    obtain ⟨S1, hS1_ne, hS1_ge, hS1_dvd, hS1_r⟩ :=
      exists_r_eq_one_block f ha hinf hn0 N0 K hN0
    have hS1_pos : ∀ i ∈ S1, 0 < a i := fun i hi => hn0 i (le_trans hN0 (hS1_ge i hi))
    have hsum1_pos := (sum_toNat_pos hS1_ne hS1_pos).1
    let y1 := (∑ i ∈ S1, a i).toNat
    have hy1_pos : 0 < y1 := by omega
    have hy1_lt : y1 < 2 ^ g f (v2 y1) := lt_pow_of_r_eq_one (g f) (lt_g f) hy1_pos hS1_r
    have hK_le : K ≤ v2 y1 := le_v2_of_pow_dvd hy1_pos hS1_dvd
    let N1 := max N0 (S1.sup id + 1)
    have hN1_ge : n0 ≤ N1 := le_trans hN0 (le_max_left _ _)
    obtain ⟨S2, hS2_ne, hS2_ge, hS2_dvd, hS2_r⟩ :=
      ih N1 (g f (v2 y1)) hN1_ge
    have hS2_pos : ∀ i ∈ S2, 0 < a i := fun i hi => hn0 i (le_trans hN1_ge (hS2_ge i hi))
    have hsum2_pos := (sum_toNat_pos hS2_ne hS2_pos).1
    let y2 := (∑ i ∈ S2, a i).toNat
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : i ≤ S1.sup id := Finset.le_sup (f := id) hi1
      have h2 : N1 ≤ i := hS2_ge i hi2
      have h3 : S1.sup id + 1 ≤ N1 := le_max_right _ _
      omega
    refine ⟨S1 ∪ S2, hS1_ne.mono Finset.subset_union_left, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact hS1_ge i hi1
      · exact le_trans (le_max_left _ _) (hS2_ge i hi2)
    · have hsum_eq : (∑ i ∈ S1 ∪ S2, a i).toNat = y1 + y2 := by
        rw [Finset.sum_union hdisj]
        dsimp only [y1, y2]
        omega
      rw [hsum_eq]
      have hK_lt : K < g f (v2 y1) := lt_of_le_of_lt hK_le (lt_g f (v2 y1))
      exact dvd_add hS1_dvd (dvd_trans (Nat.pow_dvd_pow 2 (le_of_lt hK_lt)) hS2_dvd)
    · have hsum_eq : (∑ i ∈ S1 ∪ S2, a i).toNat = y1 + y2 := by
        rw [Finset.sum_union hdisj]
        dsimp only [y1, y2]
        omega
      rw [hsum_eq, r_add (g f) (lt_g f) hy1_pos hy1_lt hS2_dvd, hS2_r]
      omega

end Erdos948Proof

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f, k, hk, hcol⟩
  let colouring : ℤ → Fin k := fun z =>
    if 0 < z then ⟨min (Erdos948Proof.r (Erdos948Proof.g f) (Erdos948Proof.lt_g f) z.toNat - 1) (k - 1), by omega⟩
    else ⟨0, hk⟩
  obtain ⟨a, ha, hinf, c, hc⟩ := hcol colouring
  obtain ⟨n0, hn0⟩ := Erdos948Proof.strictMono_eventually_pos ha
  obtain ⟨S, hS_ne, hS_ge, _, hS_r⟩ :=
    Erdos948Proof.exists_r_eq_succ f ha hinf hn0 c.val n0 0 (le_refl n0)
  have hS_pos : ∀ i ∈ S, 0 < a i := fun i hi => hn0 i (hS_ge i hi)
  have hsum_pos : 0 < ∑ i ∈ S, a i := Finset.sum_pos hS_pos hS_ne
  have hcol_eq : colouring (∑ i ∈ S, a i) = c := by
    dsimp only [colouring]
    rw [if_pos hsum_pos]
    ext
    simp only [hS_r, Nat.add_sub_cancel]
    have hc_lt : c.val < k := c.isLt
    omega
  exact hc S hS_ne hcol_eq

theorem Submission.monochromatic : type_of% @Erdos948.erdos_948.variants.monochromatic := by
  rintro ⟨f, k, hk, hcol⟩
  apply Submission.result
  refine ⟨f, k, by omega, fun colouring => ?_⟩
  obtain ⟨a, ha, hinf, c, hc⟩ := hcol colouring
  refine ⟨a, ha, hinf, ?_⟩
  let c' : Fin k := if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  refine ⟨c', fun S hS hEq => ?_⟩
  have hcc' : c = c' := (hc S hS).symm.trans hEq
  have hval : c.val = c'.val := congrArg Fin.val hcc'
  dsimp only [c'] at hval
  split_ifs at hval with h0 <;> simp at hval <;> omega
