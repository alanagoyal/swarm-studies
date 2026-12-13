import FormalConjectures.ErdosProblems.«818»

open scoped Pointwise
open Finset

namespace Sub818

def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / p.1

def fib (B : Finset ℤ) (l : ℚ) : Finset (ℤ × ℤ) := (B ×ˢ B).filter (fun p => slope p = l)

lemma slope_eq {p : ℤ × ℤ} (hp : 0 < p.1) {l : ℚ} (h : slope p = l) :
    (p.2 : ℚ) = l * p.1 := by
  unfold slope at h
  have : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← h]; field_simp

lemma fib_card_le (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (l : ℚ) : (fib B l).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn (fun p => p.1)
  · intro p hp
    simp only [fib, coe_filter, mem_product, Set.mem_setOf_eq] at hp
    exact hp.1.1
  · intro p hp q hq hpq
    simp only [fib, coe_filter, mem_product, Set.mem_setOf_eq] at hp hq
    have h1 := slope_eq (hB _ hp.1.1) hp.2
    have h2 := slope_eq (hB _ hq.1.1) hq.2
    simp only at hpq
    have : (p.2 : ℚ) = q.2 := by rw [h1, h2, hpq]
    exact Prod.ext hpq (by exact_mod_cast this)

lemma energy_le (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) :
    B.mulEnergy B ≤ ∑ l ∈ (B ×ˢ B).image slope, (fib B l).card ^ 2 := by
  classical
  have hdisj : Set.PairwiseDisjoint (((B ×ˢ B).image slope : Finset ℚ) : Set ℚ)
      (fun l => fib B l ×ˢ fib B l) := by
    intro l _ m _ hlm
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [fib, mem_product, mem_filter] at hx hx'
    exact hlm (hx.1.2.symm.trans hx'.1.2)
  have : ∑ l ∈ (B ×ˢ B).image slope, (fib B l).card ^ 2 =
      (((B ×ˢ B).image slope).biUnion (fun l => fib B l ×ˢ fib B l)).card := by
    rw [card_biUnion hdisj]
    simp [sq, card_product]
  rw [this, mulEnergy]
  apply card_le_card_of_injOn (fun x => ((x.1.1, x.1.2), (x.2.2, x.2.1)))
  · intro x hx
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he⟩ := hx
    simp only [mem_coe, mem_biUnion, mem_image, mem_product, fib, mem_filter]
    refine ⟨slope (x.1.1, x.1.2), ⟨(x.1.1, x.1.2), ⟨h1, h2⟩, rfl⟩, ⟨⟨h1, h2⟩, rfl⟩, ⟨h4, h3⟩, ?_⟩
    unfold slope
    simp only
    have a1 : (x.1.1 : ℚ) ≠ 0 := by exact_mod_cast (hB _ h1).ne'
    have b2 : (x.2.2 : ℚ) ≠ 0 := by exact_mod_cast (hB _ h4).ne'
    rw [div_eq_div_iff b2 a1]
    have : ((x.1.1 * x.2.1 : ℤ) : ℚ) = ((x.1.2 * x.2.2 : ℤ) : ℚ) := by rw [he]
    push_cast at this
    linarith
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hxy
    ext <;> assumption

lemma mediant {a b x y l m : ℚ} (ha : 0 < a) (hb : 0 < b) (hx : x = l * a) (hy : y = m * b)
    (hlm : l < m) : l < (x + y) / (a + b) ∧ (x + y) / (a + b) < m := by
  rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor <;> nlinarith

lemma region_card (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (L : Finset ℚ) (l μ : ℚ) (hlμ : l < μ)
    (hmin : ∀ ν ∈ L, l < ν → μ ≤ ν) :
    (fib B l).card * (fib B μ).card ≤ (((B + B) ×ˢ (B + B)).filter
      (fun s => l < slope s ∧ ∀ ν ∈ L, l < ν → slope s < ν)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  · intro pq hpq
    simp only [coe_product, Set.mem_prod, mem_coe, fib, mem_filter, mem_product] at hpq
    obtain ⟨⟨⟨p1, p2⟩, hp⟩, ⟨⟨q1, q2⟩, hq⟩⟩ := hpq
    have e1 := slope_eq (hB _ p1) hp
    have e2 := slope_eq (hB _ q1) hq
    have a1 : (0 : ℚ) < pq.1.1 := by exact_mod_cast hB _ p1
    have b1 : (0 : ℚ) < pq.2.1 := by exact_mod_cast hB _ q1
    have hm := mediant a1 b1 e1 e2 hlμ
    simp only [mem_coe, mem_filter, mem_product]
    have hs : slope (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2) =
        ((pq.1.2 : ℚ) + pq.2.2) / ((pq.1.1 : ℚ) + pq.2.1) := by
      unfold slope; push_cast; rfl
    refine ⟨⟨add_mem_add p1 q1, add_mem_add p2 q2⟩, ?_, ?_⟩
    · rw [hs]; exact hm.1
    · intro ν hν hlν
      rw [hs]; exact lt_of_lt_of_le hm.2 (hmin ν hν hlν)
  · intro pq hpq pq' hpq' heq
    simp only [coe_product, Set.mem_prod, mem_coe, fib, mem_filter, mem_product] at hpq hpq'
    obtain ⟨⟨⟨p1, p2⟩, hp⟩, ⟨⟨q1, q2⟩, hq⟩⟩ := hpq
    obtain ⟨⟨⟨p1', p2'⟩, hp'⟩, ⟨⟨q1', q2'⟩, hq'⟩⟩ := hpq'
    have e1 := slope_eq (hB _ p1) hp
    have e2 := slope_eq (hB _ q1) hq
    have e1' := slope_eq (hB _ p1') hp'
    have e2' := slope_eq (hB _ q1') hq'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have h1q : (pq.1.1 : ℚ) + pq.2.1 = pq'.1.1 + pq'.2.1 := by exact_mod_cast h1
    have h2q : (pq.1.2 : ℚ) + pq.2.2 = pq'.1.2 + pq'.2.2 := by exact_mod_cast h2
    have hb : (pq.2.1 : ℚ) = pq'.2.1 := by
      have : (μ - l) * ((pq.2.1 : ℚ) - pq'.2.1) = 0 := by
        rw [e1, e2, e1', e2'] at h2q
        linear_combination h2q - l * h1q
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (by linarith)
      · linarith
    have ha : (pq.1.1 : ℚ) = pq'.1.1 := by linarith
    have ha2 : (pq.1.2 : ℚ) = pq'.1.2 := by rw [e1, e1', ha]
    have hb2 : (pq.2.2 : ℚ) = pq'.2.2 := by rw [e2, e2', hb]
    have i1 : pq.1.1 = pq'.1.1 := by exact_mod_cast ha
    have i2 : pq.1.2 = pq'.1.2 := by exact_mod_cast ha2
    have i3 : pq.2.1 = pq'.2.1 := by exact_mod_cast hb
    have i4 : pq.2.2 = pq'.2.2 := by exact_mod_cast hb2
    exact Prod.ext (Prod.ext i1 i2) (Prod.ext i3 i4)

lemma key (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (t : ℕ) :
    t ^ 2 * (((B ×ˢ B).image slope).filter (fun l => t ≤ (fib B l).card)).card
      ≤ (B + B).card ^ 2 + t ^ 2 := by
  classical
  set L := ((B ×ˢ B).image slope).filter (fun l => t ≤ (fib B l).card) with hL
  set L' := L.filter (fun l => ∃ m ∈ L, l < m) with hL'
  have hcard : L.card ≤ L'.card + 1 := by
    have h0 : (L \ L').card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [hL', mem_sdiff, mem_filter, not_and, not_exists] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd h (ha.2 ha.1 b hb.1)
      · exact h
      · exact absurd h (hb.2 hb.1 a ha.1)
    have := card_le_card_sdiff_add_card (s := L) (t := L')
    omega
  set R := fun l : ℚ => ((B + B) ×ˢ (B + B)).filter
      (fun s => l < slope s ∧ ∀ ν ∈ L, l < ν → slope s < ν) with hR
  have hdisj : Set.PairwiseDisjoint (L' : Set ℚ) R := by
    intro a ha b hb hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [hR, mem_filter] at hs hs'
    simp only [hL', coe_filter, Set.mem_setOf_eq] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (hs.2.2 b hb.1 h) (not_lt.mpr hs'.2.1.le)
    · exact absurd (hs'.2.2 a ha.1 h) (not_lt.mpr hs.2.1.le)
  have hsum : ∑ l ∈ L', (R l).card ≤ (B + B).card ^ 2 := by
    rw [← card_biUnion hdisj, sq, ← card_product]
    apply card_le_card
    intro s hs
    simp only [mem_biUnion, hR, mem_filter] at hs
    obtain ⟨_, _, hs, _⟩ := hs
    exact hs
  have hterm : ∀ l ∈ L', t ^ 2 ≤ (R l).card := by
    intro l hl
    have hl2 := hl
    simp only [hL', mem_filter] at hl2
    obtain ⟨hlL, hex⟩ := hl2
    have hne : (L.filter (fun m => l < m)).Nonempty := by
      obtain ⟨m, hm, hlm⟩ := hex
      exact ⟨m, mem_filter.mpr ⟨hm, hlm⟩⟩
    set μ := (L.filter (fun m => l < m)).min' hne with hμ
    have hμmem := min'_mem _ hne
    rw [← hμ] at hμmem
    simp only [mem_filter] at hμmem
    have hmin : ∀ ν ∈ L, l < ν → μ ≤ ν := by
      intro ν hν hlν
      exact min'_le _ _ (mem_filter.mpr ⟨hν, hlν⟩)
    have hc := region_card B hB L l μ hμmem.2 hmin
    have tl : t ≤ (fib B l).card := (mem_filter.mp hlL).2
    have tμ : t ≤ (fib B μ).card := (mem_filter.mp hμmem.1).2
    calc t ^ 2 = t * t := sq t
      _ ≤ (fib B l).card * (fib B μ).card := Nat.mul_le_mul tl tμ
      _ ≤ (R l).card := hc
  have h3 : L'.card * t ^ 2 ≤ ∑ l ∈ L', (R l).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum hterm
  calc t ^ 2 * L.card ≤ t ^ 2 * (L'.card + 1) := Nat.mul_le_mul_left _ hcard
    _ = L'.card * t ^ 2 + t ^ 2 := by ring
    _ ≤ (B + B).card ^ 2 + t ^ 2 := by omega

lemma sq_eq_sum (r : ℕ) : r ^ 2 = ∑ t ∈ range r, (2 * t + 1) := by
  induction r with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ← ih]; ring

lemma layer (L : Finset ℚ) (r : ℚ → ℕ) (n : ℕ) (hr : ∀ l ∈ L, r l ≤ n) :
    ∑ l ∈ L, r l ^ 2 = ∑ t ∈ range n, (2 * t + 1) * (L.filter (fun l => t + 1 ≤ r l)).card := by
  have h1 : ∀ l ∈ L, r l ^ 2 = ∑ t ∈ range n, if t + 1 ≤ r l then 2 * t + 1 else 0 := by
    intro l hl
    rw [← sum_filter, sq_eq_sum]
    congr 1
    ext t; simp only [mem_range, mem_filter]; have := hr l hl; omega
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

lemma term_bound (t c s : ℕ) (h : (t + 1) ^ 2 * c ≤ s ^ 2 + (t + 1) ^ 2) :
    ((2 * t + 1 : ℕ) : ℝ) * c ≤ 2 * (s : ℝ) ^ 2 * (1 / ((t : ℝ) + 1)) + (2 * t + 1) := by
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hr : ((t : ℝ) + 1) ^ 2 * c ≤ (s : ℝ) ^ 2 + ((t : ℝ) + 1) ^ 2 := by exact_mod_cast h
  have hc : (c : ℝ) ≤ (s : ℝ) ^ 2 / ((t : ℝ) + 1) ^ 2 + 1 := by
    rw [div_add_one (by positivity), le_div_iff₀ (by positivity)]
    linarith
  push_cast
  have hc0 : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
  calc (2 * (t : ℝ) + 1) * c ≤ (2 * (t : ℝ) + 1) * ((s : ℝ) ^ 2 / ((t : ℝ) + 1) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (2 * (t : ℝ) + 1) / ((t : ℝ) + 1) * ((s : ℝ) ^ 2 / ((t : ℝ) + 1)) + (2 * t + 1) := by
        field_simp
    _ ≤ 2 * ((s : ℝ) ^ 2 / ((t : ℝ) + 1)) + (2 * t + 1) := by
        gcongr
        rw [div_le_iff₀ hu]; linarith
    _ = 2 * (s : ℝ) ^ 2 * (1 / ((t : ℝ) + 1)) + (2 * t + 1) := by ring

lemma harmonic_real (n : ℕ) : ∑ t ∈ range n, (1 / ((t : ℝ) + 1)) ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  unfold harmonic at this
  push_cast at this
  simpa [one_div] using this

lemma sum_odd_real (n : ℕ) : ∑ t ∈ range n, (2 * (t : ℝ) + 1) = (n : ℝ) ^ 2 := by
  have := sq_eq_sum n
  have h2 : ((n ^ 2 : ℕ) : ℝ) = ((∑ t ∈ range n, (2 * t + 1) : ℕ) : ℝ) := by rw [this]
  push_cast at h2
  linarith

lemma transfer (A B : Finset ℤ) (ε : ℤ) (hε : ε * ε = 1) (hBA : ∀ b ∈ B, ε * b ∈ A) :
    (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
  constructor
  · apply card_le_card_of_injOn (fun x => ε * x)
    · intro x hx
      simp only [mem_coe, mem_add] at hx ⊢
      obtain ⟨b, hb, c, hc, rfl⟩ := hx
      exact ⟨ε * b, hBA b hb, ε * c, hBA c hc, by ring⟩
    · intro x _ y _ hxy
      simp only at hxy
      have : ε * (ε * x) = ε * (ε * y) := by rw [hxy]
      rw [← mul_assoc, ← mul_assoc, hε] at this
      simpa using this
  · apply card_le_card
    intro x hx
    simp only [mem_mul] at hx ⊢
    obtain ⟨b, hb, c, hc, rfl⟩ := hx
    refine ⟨ε * b, hBA b hb, ε * c, hBA c hc, ?_⟩
    calc ε * b * (ε * c) = (ε * ε) * (b * c) := by ring
      _ = b * c := by rw [hε, one_mul]

lemma core (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) :
    (B.card : ℝ) ^ 4 ≤ (B * B).card *
      (2 * ((B + B).card : ℝ) ^ 2 * (1 + Real.log B.card) + (B.card : ℝ) ^ 2) := by
  have h1 := le_card_mul_mul_mulEnergy B B
  have h2 := energy_le B hB
  have h3 := layer ((B ×ˢ B).image slope) (fun l => (fib B l).card) B.card
    (fun l _ => fib_card_le B hB l)
  rw [h3] at h2
  set s := (B + B).card
  have hE : (B.mulEnergy B : ℝ) ≤ 2 * (s : ℝ) ^ 2 * (1 + Real.log B.card) + (B.card : ℝ) ^ 2 := by
    have h2r : (B.mulEnergy B : ℝ) ≤ ((∑ t ∈ range B.card, (2 * t + 1) *
        (((B ×ˢ B).image slope).filter (fun l => t + 1 ≤ (fib B l).card)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sum] at h2r
    calc (B.mulEnergy B : ℝ) ≤ _ := h2r
      _ ≤ ∑ t ∈ range B.card, (2 * (s : ℝ) ^ 2 * (1 / ((t : ℝ) + 1)) + (2 * t + 1)) := by
          apply sum_le_sum
          intro t _
          rw [Nat.cast_mul]
          apply term_bound
          exact key B hB (t + 1)
      _ = 2 * (s : ℝ) ^ 2 * ∑ t ∈ range B.card, (1 / ((t : ℝ) + 1)) +
            ∑ t ∈ range B.card, (2 * (t : ℝ) + 1) := by
          rw [sum_add_distrib, mul_sum]
      _ ≤ 2 * (s : ℝ) ^ 2 * (1 + Real.log B.card) + (B.card : ℝ) ^ 2 := by
          rw [sum_odd_real]
          gcongr
          exact harmonic_real _
  have h1r : (B.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 ≤ (B * B).card * (B.mulEnergy B : ℝ) := by
    exact_mod_cast h1
  calc (B.card : ℝ) ^ 4 = (B.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 := by ring
    _ ≤ _ := h1r
    _ ≤ _ := by gcongr

/-- Explicit Solymosi-type bound with c = 1/(256(6K²+2)). -/
theorem main (K : ℝ) (hK : 0 < K) (A : Finset ℤ) (hA : 2 ≤ A.card)
    (hAK : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    1 / (256 * (6 * K ^ 2 + 2)) * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ) := by
  obtain ⟨B, hBpos, hBs, hBm, hBc, hBn⟩ : ∃ B : Finset ℤ, (∀ b ∈ B, 0 < b) ∧
      (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card ∧
      A.card ≤ 2 * B.card + 1 ∧ B.card ≤ A.card := by
    set Ap := A.filter (fun x => 0 < x)
    set An := A.filter (fun x => x < 0)
    have hsplit : A.card ≤ Ap.card + An.card + 1 := by
      have hsub : A ⊆ Ap ∪ An ∪ {0} := by
        intro x hx
        simp only [Ap, An, mem_union, mem_filter, mem_singleton]
        rcases lt_trichotomy x 0 with h | h | h
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
      calc A.card ≤ (Ap ∪ An ∪ {0}).card := card_le_card hsub
        _ ≤ (Ap ∪ An).card + ({0} : Finset ℤ).card := card_union_le _ _
        _ ≤ Ap.card + An.card + 1 := by
          have := card_union_le Ap An
          simp only [card_singleton]; omega
    by_cases h : An.card ≤ Ap.card
    · have ht := transfer A Ap 1 (by norm_num) (by
        intro b hb; simp only [one_mul]; exact (mem_filter.mp hb).1)
      refine ⟨Ap, fun b hb => (mem_filter.mp hb).2, ht.1, ht.2, by omega,
        card_le_card (filter_subset _ _)⟩
    · have hc : (An.image (fun x => -x)).card = An.card :=
        card_image_of_injective _ neg_injective
      have ht := transfer A (An.image (fun x => -x)) (-1) (by norm_num) (by
        intro b hb
        simp only [mem_image] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        simp only [neg_mul, one_mul, neg_neg]
        exact (mem_filter.mp ha).1)
      refine ⟨An.image (fun x => -x), ?_, ht.1, ht.2, by omega, ?_⟩
      · intro b hb
        simp only [mem_image] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        have := (mem_filter.mp ha).2
        omega
      · rw [hc]; exact card_le_card (filter_subset _ _)
  have hcore := core B hBpos
  set n := A.card with hn
  set m := B.card with hm
  set s := (B + B).card
  set M' := (B * B).card
  set M := (A * A).card
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hA
  have hm1 : 1 ≤ m := by omega
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h4m : (n : ℝ) ≤ 4 * m := by
    have : n ≤ 4 * m := by omega
    exact_mod_cast this
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hBn
  have hsr : (s : ℝ) ≤ K * n := le_trans (by exact_mod_cast hBs) hAK
  have hMr : (M' : ℝ) ≤ M := by exact_mod_cast hBm
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlogm : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hmn
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1r
  have hL : 0 < Real.log n := by linarith
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hss : (s : ℝ) ^ 2 ≤ K ^ 2 * (n : ℝ) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs0 hsr 2
  have hE : 2 * (s : ℝ) ^ 2 * (1 + Real.log m) + (m : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * Real.log n * (6 * K ^ 2 + 2) := by
    have a1 : 1 + Real.log m ≤ 3 * Real.log n := by linarith
    have a2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have a3 : 2 * (s : ℝ) ^ 2 * (1 + Real.log m) ≤ 2 * (K ^ 2 * (n : ℝ) ^ 2) * (3 * Real.log n) := by
      gcongr
    have a4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (2 * Real.log n) := by
      have : (1 : ℝ) ≤ 2 * Real.log n := by linarith
      nlinarith
    nlinarith
  have hM0 : (0 : ℝ) ≤ M' := by positivity
  have hmain : (n : ℝ) ^ 4 ≤ 256 * M * ((n : ℝ) ^ 2 * Real.log n * (6 * K ^ 2 + 2)) := by
    have b1 : (n : ℝ) ^ 4 ≤ 256 * (m : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 4 ≤ (4 * (m : ℝ)) ^ 4 := by gcongr
      nlinarith
    have b2 : (M' : ℝ) * (2 * (s : ℝ) ^ 2 * (1 + Real.log m) + (m : ℝ) ^ 2) ≤
        M * ((n : ℝ) ^ 2 * Real.log n * (6 * K ^ 2 + 2)) := by
      have hE0 : 0 ≤ 2 * (s : ℝ) ^ 2 * (1 + Real.log m) + (m : ℝ) ^ 2 := by positivity
      calc _ ≤ (M' : ℝ) * ((n : ℝ) ^ 2 * Real.log n * (6 * K ^ 2 + 2)) := by gcongr
        _ ≤ _ := by gcongr
    nlinarith
  rw [div_le_iff₀ hL]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hK0 : (0 : ℝ) < 256 * (6 * K ^ 2 + 2) := by positivity
  have : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (256 * (6 * K ^ 2 + 2) * (M * Real.log n)) := by
    nlinarith
  have h5 : (n : ℝ) ^ 2 ≤ 256 * (6 * K ^ 2 + 2) * (M * Real.log n) :=
    le_of_mul_le_mul_left this hn0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK0]
  linarith

end Sub818

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  refine ⟨1, one_pos, 1 / (256 * (6 * K ^ 2 + 2)), by positivity, ?_⟩
  intro A hA hAK
  rw [Real.rpow_one]
  exact Sub818.main K hK A hA hAK

theorem Submission.solymosi : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨1 / (256 * (6 * K ^ 2 + 2)), by positivity, ?_⟩
  intro A hA hAK
  exact Sub818.main K hK A hA hAK