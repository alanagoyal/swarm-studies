import FormalConjectures.ErdosProblems.«948»

namespace Submission

open Finset

def Lseq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => Lseq f j * (2 + ∑ n ∈ range (2 * Lseq f j), n * f n)

lemma Lseq_pos (f : ℕ → ℕ) (j : ℕ) : 0 < Lseq f j := by
  induction j with
  | zero => simp [Lseq]
  | succ j ih => simp only [Lseq]; positivity

lemma Lseq_succ_ge (f : ℕ → ℕ) (j : ℕ) : 2 * Lseq f j ≤ Lseq f (j+1) := by
  simp only [Lseq]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

lemma Lseq_big (f : ℕ → ℕ) (j n : ℕ) (hn : n < 2 * Lseq f j) : n * f n < Lseq f (j+1) := by
  simp only [Lseq]
  have h1 : n * f n ≤ ∑ m ∈ range (2 * Lseq f j), m * f m :=
    Finset.single_le_sum (f := fun m => m * f m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)
  have := Lseq_pos f j
  calc n * f n < 2 + ∑ m ∈ range (2 * Lseq f j), m * f m := by omega
    _ ≤ Lseq f j * (2 + ∑ m ∈ range (2 * Lseq f j), m * f m) := Nat.le_mul_of_pos_left _ this

lemma Lseq_strictMono (f : ℕ → ℕ) : StrictMono (Lseq f) :=
  strictMono_nat_of_lt_succ (fun j => by
    have := Lseq_pos f j
    have := Lseq_succ_ge f j
    omega)

lemma Lseq_gt (f : ℕ → ℕ) (j : ℕ) : j < Lseq f j := by
  induction j with
  | zero => simp [Lseq]
  | succ j ih => have := Lseq_succ_ge f j; omega

lemma Lseq_dvd (f : ℕ → ℕ) {j j' : ℕ} (h : j ≤ j') : Lseq f j ∣ Lseq f j' := by
  induction j', h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j' _ ih => exact dvd_trans ih ⟨_, rfl⟩

def mf (f : ℕ → ℕ) (z : ℕ) : ℕ := Nat.findGreatest (fun j => Lseq f (j+2) ≤ z) z

def Cf (f : ℕ → ℕ) : ℕ → ℕ
  | z => if h : z % Lseq f (mf f z) < z then 1 + Cf f (z % Lseq f (mf f z)) else 0
termination_by z => z
decreasing_by exact h

lemma Cf_zero (f : ℕ → ℕ) : Cf f 0 = 0 := by
  rw [Cf]; simp

lemma Cf_step (f : ℕ → ℕ) (i x y : ℕ) (hi : 2 ≤ i) (hx0 : 0 < x) (hxl : x < Lseq f (i+2))
    (hdvd : Lseq f i ∣ x) (hy : y < Lseq f (i-2)) :
    Cf f (x+y) = 1 + Cf f y := by
  have hLi : Lseq f i ≤ x := Nat.le_of_dvd hx0 hdvd
  have hmono := Lseq_strictMono f
  have hup : x + y < Lseq f (i+3) := by
    have h3 : 2 * Lseq f (i+2) ≤ Lseq f (i+3) := Lseq_succ_ge f (i+2)
    have : Lseq f (i-2) ≤ Lseq f (i+2) := hmono.monotone (by omega)
    omega
  have hP : Lseq f (i - 2 + 2) ≤ x + y := by rw [show i-2+2 = i by omega]; omega
  have hiz : i - 2 ≤ x + y := by have := Lseq_gt f i; omega
  have hm_ge : i - 2 ≤ mf f (x+y) :=
    Nat.le_findGreatest (P := fun j => Lseq f (j+2) ≤ x + y) hiz hP
  have hm_spec : Lseq f (mf f (x+y) + 2) ≤ x + y :=
    Nat.findGreatest_spec (P := fun j => Lseq f (j+2) ≤ x + y) hiz hP
  have hm_le : mf f (x+y) ≤ i := by
    by_contra hc
    have : Lseq f (i+3) ≤ Lseq f (mf f (x+y) + 2) := hmono.monotone (by omega)
    omega
  have hdiv : Lseq f (mf f (x+y)) ∣ x := dvd_trans (Lseq_dvd f hm_le) hdvd
  have hyl : y < Lseq f (mf f (x+y)) := lt_of_lt_of_le hy (hmono.monotone hm_ge)
  have hmod : (x + y) % Lseq f (mf f (x+y)) = y := by
    generalize Lseq f (mf f (x+y)) = Mm at hdiv hyl ⊢
    obtain ⟨c, hc⟩ := hdiv
    rw [hc, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyl]
  conv_lhs => rw [Cf]
  rw [dif_pos (by rw [hmod]; omega), hmod]

lemma lin (a : ℕ → ℤ) (ha : StrictMono a) : ∀ j : ℕ, a 0 + j ≤ a j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have : a j < a (j+1) := ha (by omega)
    push_cast; omega

lemma block (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a) (hG : {n | a n < f n}.Infinite)
    (y N : ℕ) :
    ∃ i s t X : ℕ, 2 ≤ i ∧ y < Lseq f (i-2) ∧ N ≤ s ∧ s < t ∧
      (∑ j ∈ Finset.Ico s t, a j) = (X : ℤ) ∧ 0 < X ∧ X < Lseq f (i+2) ∧ Lseq f i ∣ X := by
  have hmono := Lseq_strictMono f
  obtain ⟨n, hnG, hn⟩ := hG.exists_gt (2 * Lseq f (y+2) + 2 * N + 2 * (a 0).natAbs + 2)
  have hnG' : a n < f n := hnG
  have hJn : y + 2 ≤ n := by have := Lseq_gt f (y+2); omega
  have hJ : 2 * Lseq f (y+2) ≤ n := by omega
  have hiJ : y + 2 ≤ Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n :=
    Nat.le_findGreatest (P := fun j => 2 * Lseq f j ≤ n) hJn hJ
  have hi_spec : 2 * Lseq f (Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => 2 * Lseq f j ≤ n) hJn hJ
  have hi_up : n < 2 * Lseq f (Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n + 1) := by
    by_contra hc
    push_neg at hc
    have h1 : Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n + 1 ≤ n := by
      have := Lseq_gt f (Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n + 1); omega
    exact Nat.findGreatest_is_greatest (P := fun j => 2 * Lseq f j ≤ n) (Nat.lt_succ_self _) h1 hc
  generalize Nat.findGreatest (fun j => 2 * Lseq f j ≤ n) n = i at hiJ hi_spec hi_up
  have hy : y < Lseq f (i-2) := lt_of_lt_of_le (Lseq_gt f y) (hmono.monotone (by omega))
  have hMpos : 0 < Lseq f i := Lseq_pos f i
  have hA : -(a 0) ≤ ((a 0).natAbs : ℤ) := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
  have hlin := lin a ha
  set M := Lseq f i with hMdef
  set s0 := n + 1 - M with hs0def
  have hs0 : N + (a 0).natAbs + 1 ≤ s0 := by omega
  have hpos : ∀ j, s0 ≤ j → 0 < a j := by
    intro j hj
    have := hlin j
    have : ((N + (a 0).natAbs + 1 : ℕ) : ℤ) ≤ (j : ℤ) := by exact_mod_cast (le_trans hs0 hj)
    push_cast at this
    omega
  let P : ℕ → ℤ := fun t => ∑ j ∈ Finset.Ico s0 (s0 + t), a j
  have hmaps : ∀ t ∈ Finset.range (M+1), (fun t => P t % (M:ℤ)) t ∈ Finset.Ico (0:ℤ) M := by
    intro t _
    simp only [Finset.mem_Ico]
    constructor
    · exact Int.emod_nonneg _ (by omega)
    · exact Int.emod_lt_of_pos _ (by omega)
  have hcard : (Finset.Ico (0:ℤ) M).card < (Finset.range (M+1)).card := by simp
  obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨u, v, huv, hvM, hmod⟩ : ∃ u v, u < v ∧ v ≤ M ∧ P u % (M:ℤ) = P v % M := by
    simp only [Finset.mem_range] at ht1 ht2
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t1, t2, h, by omega, heq⟩
    · exact ⟨t2, t1, h, by omega, heq.symm⟩
  have hsplit : P u + ∑ j ∈ Finset.Ico (s0+u) (s0+v), a j = P v :=
    Finset.sum_Ico_consecutive a (by omega) (by omega)
  have hdvdZ : (M:ℤ) ∣ ∑ j ∈ Finset.Ico (s0+u) (s0+v), a j := by
    have := Int.ModEq.dvd hmod
    rw [← hsplit] at this
    simpa using this
  have hsumpos : 0 < ∑ j ∈ Finset.Ico (s0+u) (s0+v), a j :=
    Finset.sum_pos (fun j hj => hpos j (by simp only [Finset.mem_Ico] at hj; omega))
      (Finset.nonempty_Ico.2 (by omega))
  have hle : ∑ j ∈ Finset.Ico (s0+u) (s0+v), a j ≤ ∑ j ∈ Finset.Ico (s0+u) (s0+v), (f n : ℤ) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have : a j ≤ a n := ha.monotone (by omega)
    omega
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
  have hbig := Lseq_big f (i+1) n hi_up
  have hvu : ((s0 + v - (s0 + u) : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega)
  have hfn : (0:ℤ) ≤ (f n : ℤ) := by positivity
  have hle2 : ∑ j ∈ Finset.Ico (s0+u) (s0+v), a j ≤ ((n * f n : ℕ) : ℤ) := by
    push_cast
    nlinarith
  refine ⟨i, s0 + u, s0 + v, (∑ j ∈ Finset.Ico (s0+u) (s0+v), a j).toNat, by omega, hy, by omega,
    by omega, ?_, ?_, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hsumpos.le]
  · omega
  · have : ((∑ j ∈ Finset.Ico (s0+u) (s0+v), a j).toNat : ℤ) < ((Lseq f (i+2) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hsumpos.le]
      have : ((n * f n : ℕ) : ℤ) < ((Lseq f (i+2) : ℕ) : ℤ) := by exact_mod_cast hbig
      omega
    exact_mod_cast this
  · have : ((M : ℕ) : ℤ) ∣ ((∑ j ∈ Finset.Ico (s0+u) (s0+v), a j).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hsumpos.le]; exact hdvdZ
    exact_mod_cast this

lemma build (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a) (hG : {n | a n < f n}.Infinite) :
    ∀ m : ℕ, ∃ S : Finset ℕ, (m ≠ 0 → S.Nonempty) ∧
      ∃ Y : ℕ, (∑ j ∈ S, a j) = (Y:ℤ) ∧ Cf f Y = m := by
  intro m
  induction m with
  | zero => exact ⟨∅, by simp, 0, by simp, Cf_zero f⟩
  | succ m ih =>
    obtain ⟨S, -, Y, hY, hC⟩ := ih
    obtain ⟨i, s, t, X, hi2, hyi, hNs, hst, hsum, hX0, hXl, hdvd⟩ :=
      block f a ha hG Y (S.sup id + 1)
    have hdisj : Disjoint S (Finset.Ico s t) := by
      rw [Finset.disjoint_left]
      intro j hjS hjB
      have : j ≤ S.sup id := Finset.le_sup (f := id) hjS
      simp only [Finset.mem_Ico] at hjB
      omega
    refine ⟨S ∪ Finset.Ico s t, fun _ => ?_, X + Y, ?_, ?_⟩
    · exact (Finset.nonempty_Ico.2 hst).mono Finset.subset_union_right
    · rw [Finset.sum_union hdisj, hY, hsum]; push_cast; ring
    · rw [Cf_step f i X Y hi2 hX0 hXl hdvd hyi, hC]; ring

end Submission

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f, k, hk, h⟩
  obtain ⟨a, ha, hG, c, hc⟩ := h (fun z => ⟨Submission.Cf f z.toNat % k, Nat.mod_lt _ hk⟩)
  have hm0 : (if c.val = 0 then k else c.val) ≠ 0 := by split_ifs <;> omega
  obtain ⟨S, hS, Y, hY, hC⟩ := Submission.build f a ha hG (if c.val = 0 then k else c.val)
  apply hc S (hS hm0)
  rw [hY]
  apply Fin.ext
  simp only [Int.toNat_natCast, hC]
  split_ifs with h0
  · simp [h0]
  · exact Nat.mod_eq_of_lt c.isLt
