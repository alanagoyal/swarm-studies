import FormalConjectures.ErdosProblems.«948»

namespace Oak948
open Finset

section
variable (f : ℕ → ℕ)

def G (N : ℕ) : ℕ := ∑ i ∈ range (2*N+1), f i

def B : ℕ → ℕ
  | 0 => 1
  | j+1 => B j * (2 * (G f (B j) + 1))

lemma B_zero : B f 0 = 1 := rfl

lemma B_succ (j : ℕ) : B f (j+1) = B f j * (2 * (G f (B f j) + 1)) := rfl

lemma B_pos (j : ℕ) : 0 < B f j := by
  induction j with
  | zero => rw [B_zero]; omega
  | succ j ih => rw [B_succ]; positivity

lemma B_dvd_succ (j : ℕ) : B f j ∣ B f (j+1) := ⟨_, B_succ f j⟩

lemma B_succ_ge (j : ℕ) : 2 * B f j ≤ B f (j+1) := by
  rw [B_succ]
  have := B_pos f j
  nlinarith

lemma B_mono : Monotone (B f) := by
  apply monotone_nat_of_le_succ
  intro j
  have := B_succ_ge f j
  omega

lemma B_dvd {i j : ℕ} (h : i ≤ j) : B f i ∣ B f j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih => exact ih.trans (B_dvd_succ f j)

lemma lt_B (j : ℕ) : j < B f j := by
  induction j with
  | zero => rw [B_zero]; omega
  | succ j ih => have := B_succ_ge f j; omega

def ind (x i : ℕ) : ℕ := if B f i ≤ x % B f (i+1) then 1 else 0

def cnt (N x : ℕ) : ℕ := ∑ i ∈ range N, ind f x i

lemma gap {d r N y : ℕ} (hr : d ∣ r) (hN : d ∣ N) (hlt : r < N) (hy : y < d) :
    r + y < N := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hN
  have hab : a + 1 ≤ b := by
    by_contra hcon
    have : d * b ≤ d * a := Nat.mul_le_mul_left d (by omega)
    omega
  have : d * (a+1) ≤ d * b := Nat.mul_le_mul_left d hab
  rw [mul_add, mul_one] at this
  omega

lemma ind_add {m x y : ℕ} (hx : B f m ∣ x) (hy : y < B f m) (i : ℕ) :
    ind f (x+y) i = ind f x i + ind f y i := by
  unfold ind
  have hBi := B_pos f i
  by_cases him : i + 1 ≤ m
  · have hd : B f (i+1) ∣ x := (B_dvd f him).trans hx
    have h1 : (x + y) % B f (i+1) = y % B f (i+1) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    rw [h1, Nat.mod_eq_zero_of_dvd hd, if_neg (show ¬ B f i ≤ 0 by omega), zero_add]
  · have hmi : m ≤ i := by omega
    have hd1 : B f m ∣ B f (i+1) := B_dvd f (by omega)
    have hd0 : B f m ∣ B f i := B_dvd f hmi
    have hBmi : B f m ≤ B f i := B_mono f hmi
    have hBi1 : B f i ≤ B f (i+1) := B_mono f (Nat.le_succ i)
    have hy' : y % B f (i+1) = y := Nat.mod_eq_of_lt (by omega)
    have hr : B f m ∣ x % B f (i+1) := (Nat.dvd_mod_iff hd1).mpr hx
    have hrlt : x % B f (i+1) < B f (i+1) := Nat.mod_lt _ (B_pos f _)
    have hsum : (x + y) % B f (i+1) = x % B f (i+1) + y := by
      rw [Nat.add_mod, hy']
      exact Nat.mod_eq_of_lt (gap hr hd1 hrlt hy)
    rw [hsum, hy', if_neg (show ¬ B f i ≤ y by omega), add_zero]
    by_cases hc : B f i ≤ x % B f (i+1)
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg]
      have := gap hr hd0 (by omega) hy
      omega

lemma cnt_add {m x y : ℕ} (hx : B f m ∣ x) (hy : y < B f m) (N : ℕ) :
    cnt f N (x+y) = cnt f N x + cnt f N y := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => ind_add f hx hy i)

lemma ind_small {x i : ℕ} (h : x < B f i) : ind f x i = 0 := by
  unfold ind
  rw [if_neg]
  have := Nat.mod_le x (B f (i+1))
  omega

lemma cnt_stable {N x : ℕ} (h : x < B f N) (d : ℕ) : cnt f (N+d) x = cnt f N x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold cnt at *
    rw [← add_assoc, Finset.sum_range_succ, ih,
      ind_small f (lt_of_lt_of_le h (B_mono f (Nat.le_add_right N d))), add_zero]

lemma cnt_eq {N₁ N₂ x : ℕ} (h1 : x < B f N₁) (h2 : x < B f N₂) :
    cnt f N₁ x = cnt f N₂ x := by
  rcases le_total N₁ N₂ with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (cnt_stable f h1 d).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact cnt_stable f h2 d

lemma cnt_zero (N : ℕ) : cnt f N 0 = 0 := by
  unfold cnt
  apply Finset.sum_eq_zero
  intro i _
  exact ind_small f (B_pos f i)

lemma cnt_block {j x : ℕ} (hx0 : 0 < x) (hd : B f j ∣ x) (hlt : x < B f (j+1+1)) :
    1 ≤ cnt f (j+1+1) x ∧ cnt f (j+1+1) x ≤ 2 := by
  have hz : ∑ i ∈ range j, ind f x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i + 1 ≤ j := Finset.mem_range.mp hi
    have hdx : B f (i+1) ∣ x := (B_dvd f hi').trans hd
    unfold ind
    rw [Nat.mod_eq_zero_of_dvd hdx, if_neg]
    have := B_pos f i
    omega
  have hc : cnt f (j+1+1) x = ind f x j + ind f x (j+1) := by
    unfold cnt
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz, zero_add]
  have h1 : ind f x j ≤ 1 := by unfold ind; split_ifs <;> omega
  have h2 : ind f x (j+1) ≤ 1 := by unfold ind; split_ifs <;> omega
  refine ⟨?_, by omega⟩
  rw [hc]
  by_cases hs : x < B f (j+1)
  · have : ind f x j = 1 := by
      unfold ind
      rw [Nat.mod_eq_of_lt hs, if_pos]
      obtain ⟨c, rfl⟩ := hd
      rcases c with _ | c
      · simp at hx0
      · rw [mul_add, mul_one]; omega
    omega
  · have : ind f x (j+1) = 1 := by
      unfold ind
      rw [Nat.mod_eq_of_lt hlt, if_pos (by omega)]
    omega

lemma sm_ge {a : ℕ → ℤ} (ha : StrictMono a) (i : ℕ) : a 0 + i ≤ a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ha (show i < i + 1 by omega)
    push_cast
    omega

lemma block {a : ℕ → ℤ} (ha : StrictMono a) (hinf : {n | a n < f n}.Infinite) (M J : ℕ) :
    ∃ T : Finset ℕ, (∀ i ∈ T, M ≤ i) ∧ ∃ j, J ≤ j ∧ ∃ x : ℕ, ∑ i ∈ T, a i = (x : ℤ) ∧
      0 < x ∧ B f j ∣ x ∧ x < B f (j+1+1) := by
  classical
  obtain ⟨P, hP⟩ := exists_nat_gt (-(a 0))
  obtain ⟨n, hn, hnlt⟩ := hinf.exists_gt (2*(M+P) + 2 * B f J + 2)
  have hn' : a n < f n := hn
  have hex : ∃ j, n < 2 * B f j := ⟨n, by have := lt_B f n; omega⟩
  have hfind_pos : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, B_zero] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hup : n < 2 * B f (j+1) := by
    have := Nat.find_spec hex
    rw [hj] at this
    exact this
  have hlow : 2 * B f j ≤ n := by
    have := Nat.find_min hex (show j < Nat.find hex by omega)
    omega
  have hJ : J ≤ j := by
    by_contra hcon
    have := B_mono f (show j + 1 ≤ J by omega)
    omega
  set L := B f j with hLdef
  have hLpos : 0 < L := B_pos f j
  set s := n + 1 - L with hs
  let S : ℕ → ℤ := fun t => ∑ i ∈ Finset.Ico s (s+t), a i
  let g : ℕ → ℤ := fun t => S t % (L : ℤ)
  have hmaps : ∀ t ∈ range (L+1), g t ∈ Finset.Ico (0:ℤ) L := by
    intro t _
    rw [Finset.mem_Ico]
    constructor
    · exact Int.emod_nonneg _ (by omega)
    · exact Int.emod_lt_of_pos _ (by omega)
  have hcard : (Finset.Ico (0:ℤ) L).card < (range (L+1)).card := by
    rw [Int.card_Ico, Finset.card_range]
    omega
  obtain ⟨t1, ht1, t2, ht2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have ht1' := Finset.mem_range.mp ht1
  have ht2' := Finset.mem_range.mp ht2
  obtain ⟨u, v, huv, hvL, hg⟩ : ∃ u v, u < v ∧ v ≤ L ∧ g u = g v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t1, t2, h, by omega, heq⟩
    · exact ⟨t2, t1, h, by omega, heq.symm⟩
  set T := Finset.Ico (s+u) (s+v) with hT
  have hsplit : S v = S u + ∑ i ∈ T, a i := by
    simp only [S, hT]
    rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
  have hmod : Int.ModEq L (S u) (S v) := hg
  have hdvdZ : (L:ℤ) ∣ ∑ i ∈ T, a i := by
    have := hmod.dvd
    rw [hsplit] at this
    simpa using this
  have hTne : T.Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hmemT : ∀ i ∈ T, s ≤ i ∧ i ≤ n := by
    intro i hi
    rw [hT, Finset.mem_Ico] at hi
    omega
  have hpos : ∀ i ∈ T, 0 < a i := by
    intro i hi
    have h1 := (hmemT i hi).1
    have h2 := sm_ge ha i
    have h3 : (P:ℤ) ≤ (i:ℤ) := by exact_mod_cast (show P ≤ i by omega)
    linarith
  have hXpos : 0 < ∑ i ∈ T, a i := Finset.sum_pos hpos hTne
  have hXlt : ∑ i ∈ T, a i < ∑ i ∈ T, (f n : ℤ) := by
    apply Finset.sum_lt_sum_of_nonempty hTne
    intro i hi
    have := ha.monotone (hmemT i hi).2
    linarith
  have hcardT : T.card ≤ L := by
    rw [hT, Nat.card_Ico]; omega
  have hXlt2 : ∑ i ∈ T, a i < (L:ℤ) * (f n : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul] at hXlt
    have : (T.card : ℤ) ≤ L := by exact_mod_cast hcardT
    have hf0 : (0:ℤ) ≤ f n := by positivity
    nlinarith
  refine ⟨T, ?_, j, hJ, (∑ i ∈ T, a i).toNat, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := (hmemT i hi).1
    omega
  · exact (Int.toNat_of_nonneg hXpos.le).symm
  · omega
  · have hx : ((∑ i ∈ T, a i).toNat : ℤ) = ∑ i ∈ T, a i := Int.toNat_of_nonneg hXpos.le
    rw [← hx] at hdvdZ
    exact_mod_cast hdvdZ
  · have hx : ((∑ i ∈ T, a i).toNat : ℤ) = ∑ i ∈ T, a i := Int.toNat_of_nonneg hXpos.le
    have hlt : (∑ i ∈ T, a i).toNat < L * f n := by
      have : (((∑ i ∈ T, a i).toNat : ℕ) : ℤ) < ((L * f n : ℕ) : ℤ) := by
        rw [hx]; push_cast; exact hXlt2
      exact_mod_cast this
    have hfG : f n ≤ G f (B f (j+1)) := by
      unfold G
      exact Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hLle : L ≤ B f (j+1) := B_mono f (Nat.le_succ j)
    have hm : L * f n ≤ B f (j+1) * G f (B f (j+1)) := Nat.mul_le_mul hLle hfG
    rw [B_succ f (j+1)]
    have := B_pos f (j+1)
    nlinarith

end

theorem main : type_of% @Erdos948.erdos_948 := by
  classical
  rintro ⟨f, k, hk, h⟩
  let χ : ℤ → Fin k := fun z => ⟨(cnt f (z.toNat + 1) z.toNat % (2*k)) / 2, by
      have := Nat.mod_lt (cnt f (z.toNat + 1) z.toNat) (show 0 < 2*k by omega); omega⟩
  obtain ⟨a, ha, hinf, c, hc⟩ := h χ
  have claim : ∀ T : ℕ, ∃ U : Finset ℕ, ∃ M m y : ℕ, (∀ i ∈ U, i < M) ∧
      ∑ i ∈ U, a i = (y:ℤ) ∧ y < B f m ∧ (cnt f m y = T ∨ cnt f m y = T + 1) := by
    intro T
    induction T with
    | zero =>
      refine ⟨∅, 0, 0, 0, by simp, by simp, by rw [B_zero]; omega, Or.inl (cnt_zero f 0)⟩
    | succ T ih =>
      obtain ⟨U, M, m, y, hUM, hUy, hym, hcnt⟩ := ih
      rcases hcnt with hcnt | hcnt
      · obtain ⟨T', hT'M, j, hJ, x, hTx, hx0, hdx, hxlt⟩ := block f ha hinf M m
        have hdisj : Disjoint U T' := Finset.disjoint_left.mpr (fun i hiU hiT => by
          have := hUM i hiU
          have := hT'M i hiT
          omega)
        have hyj : y < B f j := lt_of_lt_of_le hym (B_mono f hJ)
        have hBj2 : B f j ≤ B f (j+1+1) := B_mono f (by omega)
        have hyj2 : y < B f (j+1+1) := by omega
        refine ⟨U ∪ T', M + T'.sup id + 1, j+1+1, y + x, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · have := hUM i hi; omega
          · have : i ≤ T'.sup id := Finset.le_sup (f := id) hi
            omega
        · rw [Finset.sum_union hdisj, hUy, hTx, Nat.cast_add]
        · have := gap hdx (B_dvd f (show j ≤ j+1+1 by omega)) hxlt hyj
          omega
        · rw [add_comm y x, cnt_add f hdx hyj, cnt_eq f hyj2 hym]
          have := cnt_block f hx0 hdx hxlt
          omega
      · exact ⟨U, M, m, y, hUM, hUy, hym, Or.inl hcnt⟩
  obtain ⟨U, M, m, y, -, hUy, hym, hcnt⟩ := claim (2 * c.val + 2 * k)
  have hcl : c.val < k := c.isLt
  have hUne : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hUy
    have hy0 : y = 0 := by exact_mod_cast hUy.symm
    rw [hy0, cnt_zero] at hcnt
    omega
  apply hc U hUne
  rw [hUy]
  apply Fin.ext
  have hyy : (y:ℤ).toNat = y := Int.toNat_natCast y
  show (cnt f ((y:ℤ).toNat + 1) (y:ℤ).toNat % (2*k)) / 2 = c.val
  rw [hyy]
  have hy1 : y < B f (y+1) := by have := lt_B f (y+1); omega
  rw [cnt_eq f hy1 hym]
  rcases hcnt with h1 | h1
  · rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [h1, show 2 * c.val + 2 * k + 1 = (2 * c.val + 1) + 2 * k by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem mono : type_of% @Erdos948.erdos_948.variants.monochromatic := by
  rintro ⟨f, k, hk, h⟩
  apply main
  refine ⟨f, k, by omega, fun col => ?_⟩
  obtain ⟨a, ha, hinf, c, hc⟩ := h col
  refine ⟨a, ha, hinf, ?_⟩
  by_cases h0 : c.val = 0
  · refine ⟨⟨1, by omega⟩, fun S hS => ?_⟩
    rw [hc S hS]
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  · refine ⟨⟨0, by omega⟩, fun S hS => ?_⟩
    rw [hc S hS]
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega

end Oak948

theorem Submission.result : type_of% @Erdos948.erdos_948 := Oak948.main

theorem Submission.monochromatic : type_of% @Erdos948.erdos_948.variants.monochromatic :=
  Oak948.mono
