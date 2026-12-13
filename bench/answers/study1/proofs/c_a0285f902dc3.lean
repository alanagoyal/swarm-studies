import FormalConjectures.ErdosProblems.«948»

namespace Submission

def L (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => L f j * (2 + ∑ n ∈ Finset.range (2 * L f j), n * f n)

lemma L_pos (f : ℕ → ℕ) : ∀ j, 0 < L f j
  | 0 => by simp [L]
  | j+1 => by simp only [L]; exact Nat.mul_pos (L_pos f j) (by omega)

lemma L_two_le (f : ℕ → ℕ) (j : ℕ) : 2 * L f j ≤ L f (j+1) := by
  simp only [L]
  calc 2 * L f j = L f j * 2 := mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

lemma L_big (f : ℕ → ℕ) (j n : ℕ) (h : n < 2 * L f j) : n * f n < L f (j+1) := by
  have h1 : n * f n ≤ ∑ m ∈ Finset.range (2 * L f j), m * f m :=
    Finset.single_le_sum (f := fun m => m * f m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)
  have hp := L_pos f j
  show n * f n < L f j * (2 + ∑ m ∈ Finset.range (2 * L f j), m * f m)
  calc n * f n ≤ ∑ m ∈ Finset.range (2 * L f j), m * f m := h1
    _ < 2 + ∑ m ∈ Finset.range (2 * L f j), m * f m := by omega
    _ = 1 * (2 + ∑ m ∈ Finset.range (2 * L f j), m * f m) := by ring
    _ ≤ L f j * (2 + ∑ m ∈ Finset.range (2 * L f j), m * f m) := Nat.mul_le_mul_right _ hp

lemma L_dvd (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : L f a ∣ L f b := by
  induction b, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ b _ ih => exact dvd_trans ih (by simp only [L]; exact Dvd.intro _ rfl)

lemma L_mono (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : L f a ≤ L f b :=
  Nat.le_of_dvd (L_pos f b) (L_dvd f h)

lemma lt_L (f : ℕ → ℕ) : ∀ j, j < L f j
  | 0 => by simp [L]
  | j+1 => by have := lt_L f j; have := L_two_le f j; omega

lemma exists_scale (f : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ i, 2 * L f i ≤ n ∧ n < 2 * L f (i+1) := by
  classical
  have h : ∃ i, n < 2 * L f (i+1) := ⟨n, by have := lt_L f (n+1); omega⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases hj : Nat.find h with _ | j
  · simp [L]; omega
  · have := Nat.find_min h (show j < Nat.find h by omega)
    push_neg at this
    exact this

lemma exists_s (f : ℕ → ℕ) (z : ℕ) : ∃ s, z < L f (s+3) := ⟨z, by have := lt_L f (z+3); omega⟩

def sc (f : ℕ → ℕ) (z : ℕ) : ℕ := Nat.find (exists_s f z)

def M (f : ℕ → ℕ) (z : ℕ) : ℕ := L f (sc f z)

lemma M_le (f : ℕ → ℕ) (z : ℕ) (hz : z ≠ 0) : M f z ≤ z := by
  unfold M sc
  rcases hj : Nat.find (exists_s f z) with _ | j
  · simp [L]; omega
  · have := Nat.find_min (exists_s f z) (show j < Nat.find (exists_s f z) by omega)
    push_neg at this
    exact le_trans (L_mono f (by omega)) this

def C (f : ℕ → ℕ) (z : ℕ) : ℕ :=
  if h : z = 0 then 0 else 1 + C f (z % M f z)
termination_by z
decreasing_by
  exact lt_of_lt_of_le (Nat.mod_lt _ (L_pos f _)) (M_le f z h)

lemma C_zero (f : ℕ → ℕ) : C f 0 = 0 := by
  rw [C]; simp

lemma C_step (f : ℕ → ℕ) (i x y : ℕ) (hx0 : 0 < x) (hx : x < L f (i+2)) (hdvd : L f i ∣ x)
    (hy : y < L f (i-2)) : C f (x + y) = 1 + C f y := by
  have hz : x + y ≠ 0 := by omega
  have hLx : L f i ≤ x := Nat.le_of_dvd hx0 hdvd
  have hs1 : sc f (x+y) ≤ i := by
    unfold sc
    apply Nat.find_min'
    have h1 : 2 * L f (i+2) ≤ L f (i+3) := L_two_le f (i+2)
    have h2 : L f (i-2) ≤ L f (i+2) := L_mono f (by omega)
    omega
  have hs2 : i - 2 ≤ sc f (x+y) := by
    by_contra hc
    push_neg at hc
    have h4 : x + y < L f (sc f (x+y) + 3) := Nat.find_spec (exists_s f (x+y))
    have h3 : L f (sc f (x+y) + 3) ≤ L f i := L_mono f (by omega)
    omega
  have hmod : (x + y) % M f (x+y) = y := by
    have hd : M f (x+y) ∣ x := dvd_trans (L_dvd f hs1) hdvd
    have hyM : y < M f (x+y) := lt_of_lt_of_le hy (L_mono f hs2)
    have hx0' : x % M f (x+y) = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hx0', zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hyM]
  rw [C, dif_neg hz, hmod]

lemma a_ge (a : ℕ → ℤ) (ha : StrictMono a) : ∀ m : ℕ, a 0 + m ≤ a m
  | 0 => by simp
  | m+1 => by have := a_ge a ha m; have := ha (show m < m + 1 by omega); push_cast; omega

lemma main_step (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a) (hinf : {n | a n < f n}.Infinite)
    (N0 y : ℕ) : ∃ (T : Finset ℕ) (N1 : ℕ), T.Nonempty ∧ (∀ m ∈ T, N0 ≤ m ∧ m < N1) ∧
      ∃ x : ℕ, (∑ m ∈ T, a m) = (x : ℤ) ∧ C f (x + y) = 1 + C f y := by
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℕ, -a 0 ≤ t0 := ⟨(-a 0).toNat, Int.self_le_toNat _⟩
  obtain ⟨n, hn, hnB⟩ := hinf.exists_gt (2 * (L f (y+2) + N0 + t0 + 1))
  have hn' : a n < f n := hn
  obtain ⟨i, hi1, hi2⟩ := exists_scale f n (by omega)
  have hiy : y + 2 ≤ i := by
    by_contra hc
    have := L_mono f (show i + 1 ≤ y + 2 by omega)
    omega
  have hLipos : 0 < L f i := L_pos f i
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = n + 1 - L f i := ⟨_, rfl⟩
  have hpos : ∀ m, s0 ≤ m → 0 < a m := by
    intro m hm
    have := a_ge a ha m
    have : (t0 : ℤ) < m := by exact_mod_cast (show t0 < m by omega)
    omega
  let P : ℕ → ℤ := fun j => ∑ m ∈ Finset.Ico s0 (s0 + j), a m
  have hpig : ∃ j1 j2, j1 < j2 ∧ j2 ≤ L f i ∧ ((L f i : ℕ) : ℤ) ∣ P j2 - P j1 := by
    have hmaps : ∀ j ∈ Finset.range (L f i + 1),
        (fun j => (P j % ((L f i : ℕ) : ℤ)).toNat) j ∈ Finset.range (L f i) := by
      intro j _
      simp only [Finset.mem_range]
      have h1 : 0 ≤ P j % ((L f i : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : P j % ((L f i : ℕ) : ℤ) < L f i := Int.emod_lt_of_pos _ (by omega)
      generalize P j % ((L f i : ℕ) : ℤ) = r at h1 h2 ⊢
      omega
    obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmaps
    simp only [Finset.mem_range] at hj1 hj2
    have h1 : 0 ≤ P j1 % ((L f i : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ P j2 % ((L f i : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
    have heq2 : (P j1 % ((L f i : ℕ) : ℤ)).toNat = (P j2 % ((L f i : ℕ) : ℤ)).toNat := heq
    have heq' : P j1 % ((L f i : ℕ) : ℤ) = P j2 % ((L f i : ℕ) : ℤ) := by
      calc P j1 % ((L f i : ℕ) : ℤ) = ((P j1 % ((L f i : ℕ) : ℤ)).toNat : ℤ) :=
            (Int.toNat_of_nonneg h1).symm
        _ = ((P j2 % ((L f i : ℕ) : ℤ)).toNat : ℤ) := by rw [heq2]
        _ = P j2 % ((L f i : ℕ) : ℤ) := Int.toNat_of_nonneg h2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨j1, j2, h, by omega, Int.ModEq.dvd heq'⟩
    · exact ⟨j2, j1, h, by omega, Int.ModEq.dvd heq'.symm⟩
  obtain ⟨j1, j2, hj12, hj2, hdvd⟩ := hpig
  obtain ⟨T, hT⟩ : ∃ T, T = Finset.Ico (s0 + j1) (s0 + j2) := ⟨_, rfl⟩
  have hsumT : ∑ m ∈ T, a m = P j2 - P j1 := by
    rw [hT]
    show _ = (∑ m ∈ Finset.Ico s0 (s0+j2), a m) - ∑ m ∈ Finset.Ico s0 (s0+j1), a m
    rw [← Finset.sum_Ico_consecutive a (show s0 ≤ s0 + j1 by omega)
      (show s0 + j1 ≤ s0 + j2 by omega)]
    ring
  have hTne : T.Nonempty := by rw [hT]; exact Finset.nonempty_Ico.2 (by omega)
  have hTmem : ∀ m ∈ T, s0 ≤ m ∧ m ≤ n := by
    intro m hm; rw [hT, Finset.mem_Ico] at hm; omega
  have hXpos : 0 < ∑ m ∈ T, a m := Finset.sum_pos (fun m hm => hpos m (hTmem m hm).1) hTne
  have hXle : ∑ m ∈ T, a m ≤ (T.card : ℤ) * a n := by
    have := Finset.sum_le_card_nsmul T a (a n) (fun m hm => ha.monotone (hTmem m hm).2)
    rw [nsmul_eq_mul] at this
    exact this
  have hcard : T.card ≤ n := by rw [hT, Nat.card_Ico]; omega
  have hbig := L_big f (i+1) n hi2
  have han : 0 < a n := hpos n (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x:ℤ) = ∑ m ∈ T, a m := ⟨_, Int.toNat_of_nonneg hXpos.le⟩
  refine ⟨T, n + 1, hTne, fun m hm => ⟨by have := (hTmem m hm).1; omega,
    by have := (hTmem m hm).2; omega⟩, x, hx.symm, ?_⟩
  apply C_step f i
  · omega
  · have h3 : (T.card:ℤ) * a n ≤ (n:ℤ) * a n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) han.le
    have h4 : (n:ℤ) * a n ≤ (n:ℤ) * (f n : ℤ) := mul_le_mul_of_nonneg_left hn'.le (by positivity)
    have h5 : ((n * f n : ℕ) : ℤ) < (L f (i+1+1) : ℤ) := by exact_mod_cast hbig
    push_cast at h5
    have : (x:ℤ) < (L f (i+2) : ℤ) := by linarith
    exact_mod_cast this
  · rw [← hsumT, ← hx] at hdvd
    exact_mod_cast hdvd
  · exact lt_of_lt_of_le (lt_L f y) (L_mono f (by omega))

lemma iter (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a) (hinf : {n | a n < f n}.Infinite) :
    ∀ t : ℕ, ∃ (S : Finset ℕ) (N : ℕ) (y : ℕ), (∀ m ∈ S, m < N) ∧
      (∑ m ∈ S, a m) = (y:ℤ) ∧ C f y = t ∧ (0 < t → S.Nonempty)
  | 0 => ⟨∅, 0, 0, by simp, by simp, C_zero f, by simp⟩
  | t+1 => by
    obtain ⟨S, N, y, hSN, hsum, hC, -⟩ := iter f a ha hinf t
    obtain ⟨T, N1, hTne, hT, x, hx, hCx⟩ := main_step f a ha hinf N y
    have hdisj : Disjoint S T := Finset.disjoint_left.2 fun m hmS hmT => by
      have := hSN m hmS; have := (hT m hmT).1; omega
    refine ⟨S ∪ T, N1 + N, x + y, ?_, ?_, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_union.1 hm with h | h
      · have := hSN m h; omega
      · have := (hT m h).2; omega
    · rw [Finset.sum_union hdisj, hsum, hx]; push_cast; ring
    · rw [hCx, hC]; ring
    · intro _; exact hTne.mono Finset.subset_union_right

theorem result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f, k, hk, H⟩
  obtain ⟨a, ha, hinf, c, hc⟩ := H (fun z => ⟨C f z.toNat % k, Nat.mod_lt _ hk⟩)
  obtain ⟨t, ht0, htc⟩ : ∃ t, 0 < t ∧ t % k = c.val := by
    by_cases h : c.val = 0
    · exact ⟨k, hk, by rw [h, Nat.mod_self]⟩
    · exact ⟨c.val, by omega, Nat.mod_eq_of_lt c.isLt⟩
  obtain ⟨S, N, y, -, hsum, hC, hne⟩ := iter f a ha hinf t
  apply hc S (hne ht0)
  apply Fin.ext
  show C f (∑ i ∈ S, a i).toNat % k = c.val
  rw [hsum, Int.toNat_natCast, hC, htc]

end Submission
