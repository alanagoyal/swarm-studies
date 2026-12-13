import FormalConjectures.ErdosProblems.«818»

open scoped Pointwise

namespace Sub818

def sl (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

def P (B : Finset ℤ) (l : ℚ) : Finset (ℤ × ℤ) := (B ×ˢ B).filter (fun p => sl p = l)

lemma sl_eq {p : ℤ × ℤ} (hp : 0 < p.1) {l : ℚ} (h : sl p = l) : (p.2 : ℚ) = l * p.1 := by
  unfold sl at h
  have : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← h]; field_simp

lemma sl_eq_iff {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1) :
    sl p = sl q ↔ p.2 * q.1 = q.2 * p.1 := by
  unfold sl
  have hp' : (p.1:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q.1:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [div_eq_div_iff hp' hq']
  constructor <;> intro h <;> exact_mod_cast h

lemma P_card_le (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (l : ℚ) : (P B l).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    simp only [P, Finset.coe_filter, Finset.mem_product] at hp
    exact hp.1.1
  · intro p hp q hq hpq
    simp only [P, Finset.coe_filter, Finset.mem_product] at hp hq
    have e1 := sl_eq (hB _ hp.1.1) hp.2
    have e2 := sl_eq (hB _ hq.1.1) hq.2
    have hpq' : (p.1:ℚ) = q.1 := by exact_mod_cast hpq
    have : (p.2:ℚ) = q.2 := by rw [e1, e2, hpq']
    exact Prod.ext hpq (by exact_mod_cast this)

lemma ratio_mul (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) :
    (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun pq : (ℤ×ℤ)×(ℤ×ℤ) => sl pq.1 = sl pq.2)).card =
    (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
      (fun pq : (ℤ×ℤ)×(ℤ×ℤ) => pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2)).card := by
  apply Finset.card_nbij' (fun pq => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2)))
    (fun pq => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2)))
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.coe_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := h
    rw [sl_eq_iff (hB a ha) (hB c hc)] at he
    exact ⟨⟨⟨ha, hd⟩, hc, hb⟩, by linear_combination -he⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.coe_filter, Finset.mem_product] at h ⊢
    obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, he⟩ := h
    refine ⟨⟨⟨ha, hd⟩, hc, hb⟩, ?_⟩
    rw [sl_eq_iff (hB a ha) (hB c hc)]
    linear_combination -he
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; rfl

lemma mediant {p q : ℤ × ℤ} (hp : 0 < p.1) (hq : 0 < q.1) (h : sl p < sl q) :
    sl p < sl (p + q) ∧ sl (p + q) < sl q := by
  have hp' : (0:ℚ) < p.1 := by exact_mod_cast hp
  have hq' : (0:ℚ) < q.1 := by exact_mod_cast hq
  unfold sl at *
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  rw [div_lt_div_iff₀ hp' hq'] at h
  constructor
  · rw [div_lt_div_iff₀ hp' (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hq']; nlinarith

lemma add_inj {B : Finset ℤ} (hB : ∀ b ∈ B, 0 < b) {l m : ℚ} (hlm : l ≠ m)
    {p q p' q' : ℤ × ℤ} (hp : p ∈ P B l) (hq : q ∈ P B m) (hp' : p' ∈ P B l) (hq' : q' ∈ P B m)
    (h : p + q = p' + q') : p = p' ∧ q = q' := by
  simp only [P, Finset.mem_filter, Finset.mem_product] at hp hq hp' hq'
  have e1 := sl_eq (hB _ hp.1.1) hp.2
  have e2 := sl_eq (hB _ hq.1.1) hq.2
  have e3 := sl_eq (hB _ hp'.1.1) hp'.2
  have e4 := sl_eq (hB _ hq'.1.1) hq'.2
  have h1 : p.1 + q.1 = p'.1 + q'.1 := congrArg Prod.fst h
  have h2 : p.2 + q.2 = p'.2 + q'.2 := congrArg Prod.snd h
  have h1' : ((p.1:ℚ) - p'.1) = q'.1 - q.1 := by
    have : ((p.1 + q.1 : ℤ):ℚ) = ((p'.1 + q'.1 : ℤ) : ℚ) := by rw [h1]
    push_cast at this; linarith
  have h2' : ((p.2:ℚ) - p'.2) = q'.2 - q.2 := by
    have : ((p.2 + q.2 : ℤ):ℚ) = ((p'.2 + q'.2 : ℤ) : ℚ) := by rw [h2]
    push_cast at this; linarith
  have key : (l - m) * ((p.1:ℚ) - p'.1) = 0 := by
    linear_combination -e1 + e3 + h2' + e4 - e2 - m * h1'
  rcases mul_eq_zero.mp key with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hlm
  · have a1 : (p.1:ℚ) = p'.1 := by linarith
    have a2 : (p.2:ℚ) = p'.2 := by rw [e1, e3, a1]
    have b1 : p.1 = p'.1 := by exact_mod_cast a1
    have b2 : p.2 = p'.2 := by exact_mod_cast a2
    have hpp : p = p' := Prod.ext b1 b2
    refine ⟨hpp, ?_⟩
    rw [hpp] at h
    exact add_left_cancel h

lemma geom (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (N : ℕ) (L : Finset ℚ)
    (hL : ∀ l ∈ L, N ≤ (P B l).card) :
    ∃ T : Finset (ℤ × ℤ), T ⊆ (B + B) ×ˢ (B + B) ∧ (L.card - 1) * N ^ 2 ≤ T.card ∧
      ∀ t ∈ T, ∀ μ : ℚ, (∀ l ∈ L, l ≤ μ) → sl t < μ := by
  induction L using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a s has ih =>
    obtain ⟨T, hTsub, hTcard, hTsl⟩ := ih (fun l hl => hL l (Finset.mem_insert_of_mem hl))
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    · set m := s.max' hne with hmdef
      have hm : m ∈ s := s.max'_mem hne
      have hma : m < a := has m hm
      have has' : a ∉ s := fun h => lt_irrefl _ (has a h)
      set U := (P B m ×ˢ P B a).image (fun pq => pq.1 + pq.2) with hU
      have hUmem : ∀ u ∈ U, ∃ p ∈ P B m, ∃ q ∈ P B a, p + q = u := by
        intro u hu
        obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_product] at hpq
        exact ⟨p, hpq.1, q, hpq.2, rfl⟩
      have hUsl : ∀ u ∈ U, m < sl u ∧ sl u < a := by
        intro u hu
        obtain ⟨p, hp, q, hq, rfl⟩ := hUmem u hu
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp hq
        have := mediant (hB _ hp.1.1) (hB _ hq.1.1) (by rw [hp.2, hq.2]; exact hma)
        rw [hp.2, hq.2] at this
        exact this
      have hUcard : U.card = (P B m).card * (P B a).card := by
        rw [hU, Finset.card_image_of_injOn, Finset.card_product]
        rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hpq hpq'
        have := add_inj hB (ne_of_lt hma) hpq.1 hpq.2 hpq'.1 hpq'.2 heq
        rw [this.1, this.2]
      have hdisj : Disjoint T U := by
        rw [Finset.disjoint_left]
        intro t ht htU
        have h1 := hTsl t ht m (fun l hl => s.le_max' l hl)
        have h2 := (hUsl t htU).1
        linarith
      refine ⟨T ∪ U, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hTsub hx
        · obtain ⟨p, hp, q, hq, rfl⟩ := hUmem x hx
          simp only [P, Finset.mem_filter, Finset.mem_product] at hp hq
          simp only [Finset.mem_product, Prod.fst_add, Prod.snd_add]
          exact ⟨Finset.add_mem_add hp.1.1 hq.1.1, Finset.add_mem_add hp.1.2 hq.1.2⟩
      · rw [Finset.card_union_of_disjoint hdisj, hUcard, Finset.card_insert_of_notMem has']
        have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hne
        have hN : N * N ≤ (P B m).card * (P B a).card :=
          Nat.mul_le_mul (hL m (Finset.mem_insert_of_mem hm)) (hL a (Finset.mem_insert_self a s))
        have e : (s.card + 1 - 1) * N ^ 2 = (s.card - 1) * N ^ 2 + N * N := by
          have : s.card = (s.card - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp only [Nat.add_sub_cancel]
          ring
        rw [e]
        omega
      · intro t ht μ hμ
        rcases Finset.mem_union.mp ht with ht | ht
        · exact hTsl t ht μ (fun l hl => hμ l (Finset.mem_insert_of_mem hl))
        · exact lt_of_lt_of_le (hUsl t ht).2 (hμ a (Finset.mem_insert_self a s))

lemma energy_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (f : α → β) :
    ((X ×ˢ X).filter (fun pq => f pq.1 = f pq.2)).card =
      ∑ y ∈ X.image f, ((X.filter (fun x => f x = y)).card) ^ 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => f pq.1) (t := X.image f)]
  · apply Finset.sum_congr rfl
    intro y _
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hy⟩
      exact ⟨⟨ha, hy⟩, hb, hab.symm.trans hy⟩
    · rintro ⟨⟨ha, hya⟩, hb, hyb⟩
      exact ⟨⟨⟨ha, hb⟩, hya.trans hyb.symm⟩, hya⟩
  · intro pq hpq
    simp only [Finset.coe_filter, Finset.mem_product] at hpq
    exact Finset.mem_image_of_mem f hpq.1.1

lemma cs_energy {α β : Type*} [DecidableEq α] [DecidableEq β] (X : Finset α) (f : α → β) :
    X.card ^ 2 ≤ (X.image f).card * ((X ×ˢ X).filter (fun pq => f pq.1 = f pq.2)).card := by
  rw [energy_eq, Finset.card_eq_sum_card_image f X]
  exact sq_sum_le_card_mul_sum_sq

lemma card_le_add (B : Finset ℤ) : B.card ≤ (B + B).card := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp
  · apply Finset.card_le_card_of_injOn (· + b0)
    · intro x hx; exact Finset.add_mem_add hx hb0
    · intro x _ y _ h; simpa using h

lemma class_bound (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) (j : ℕ) :
    ∑ l ∈ ((B ×ˢ B).image sl).filter (fun l => Nat.log 2 (P B l).card = j), (P B l).card ^ 2
      ≤ 8 * (B + B).card ^ 2 := by
  set L := ((B ×ˢ B).image sl).filter (fun l => Nat.log 2 (P B l).card = j) with hLdef
  have hpos : ∀ l ∈ L, 0 < (P B l).card := by
    intro l hl
    simp only [hLdef, Finset.mem_filter, Finset.mem_image] at hl
    obtain ⟨⟨p, hp, rfl⟩, _⟩ := hl
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hlo : ∀ l ∈ L, 2 ^ j ≤ (P B l).card := by
    intro l hl
    have := hpos l hl
    have hj : Nat.log 2 (P B l).card = j := (Finset.mem_filter.mp hl).2
    rw [← hj]; exact Nat.pow_log_le_self 2 this.ne'
  have hhi : ∀ l ∈ L, (P B l).card < 2 ^ (j+1) := by
    intro l hl
    have hj : Nat.log 2 (P B l).card = j := (Finset.mem_filter.mp hl).2
    rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨T, hTsub, hTcard, -⟩ := geom B hB (2^j) L hlo
  have hT : T.card ≤ (B+B).card ^ 2 := by
    have := Finset.card_le_card hTsub
    rw [Finset.card_product] at this
    rw [sq]; exact this
  have hsum : ∑ l ∈ L, (P B l).card ^ 2 ≤ L.card * (4 * (2^j)^2) := by
    calc ∑ l ∈ L, (P B l).card ^ 2 ≤ ∑ l ∈ L, (2^(j+1))^2 := by
          apply Finset.sum_le_sum; intro l hl; exact Nat.pow_le_pow_left (hhi l hl).le 2
      _ = L.card * (4 * (2^j)^2) := by rw [Finset.sum_const, smul_eq_mul]; ring
  rcases L.eq_empty_or_nonempty with hL | ⟨l0, hl0⟩
  · rw [hL]; simp
  · have h1 : (2^j)^2 ≤ (B+B).card^2 := by
      have a1 := hlo l0 hl0
      have a2 := P_card_le B hB l0
      have a3 := card_le_add B
      exact Nat.pow_le_pow_left (a1.trans (a2.trans a3)) 2
    have hc : 1 ≤ L.card := Finset.card_pos.mpr ⟨l0, hl0⟩
    have e : L.card * (2^j)^2 = (L.card - 1) * (2^j)^2 + (2^j)^2 := by
      have : L.card = (L.card - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have h2 : L.card * (2^j)^2 ≤ 2 * (B+B).card^2 := by
      rw [e]
      have := hTcard.trans hT
      linarith
    calc ∑ l ∈ L, (P B l).card ^ 2 ≤ L.card * (4 * (2^j)^2) := hsum
      _ = 4 * (L.card * (2^j)^2) := by ring
      _ ≤ 4 * (2 * (B+B).card^2) := Nat.mul_le_mul_left 4 h2
      _ = 8 * (B + B).card ^ 2 := by ring

lemma energy_bound (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) :
    ∑ l ∈ (B ×ˢ B).image sl, (P B l).card ^ 2 ≤
      8 * (B + B).card ^ 2 * (Nat.log 2 B.card + 1) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (B ×ˢ B).image sl)
    (t := Finset.range (Nat.log 2 B.card + 1)) (g := fun l => Nat.log 2 (P B l).card)]
  · calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 B.card + 1), 8 * (B + B).card ^ 2 :=
          Finset.sum_le_sum (fun j _ => class_bound B hB j)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  · intro l _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (P_card_le B hB l)

lemma key (B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b) :
    B.card ^ 4 ≤ (B * B).card * (8 * (B + B).card ^ 2 * (Nat.log 2 B.card + 1)) := by
  have h1 : (B.card * B.card) ^ 2 ≤ (B * B).card *
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter
        (fun pq : (ℤ×ℤ)×(ℤ×ℤ) => pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2)).card := by
    have := cs_energy (B ×ˢ B) (fun p : ℤ × ℤ => p.1 * p.2)
    rw [Finset.card_product, ← Finset.mul_def] at this
    exact this
  have h2 := ratio_mul B hB
  have h3 := energy_eq (B ×ˢ B) sl
  calc B.card ^ 4 = (B.card * B.card) ^ 2 := by ring
    _ ≤ _ := h1
    _ = (B * B).card * ∑ l ∈ (B ×ˢ B).image sl, (P B l).card ^ 2 := by
        rw [← h2, h3]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (energy_bound B hB)

lemma reduce (A : Finset ℤ) : ∃ B : Finset ℤ, (∀ b ∈ B, 0 < b) ∧ A.card ≤ 2 * B.card + 1 ∧
    B.card ≤ A.card ∧ (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
  set Ap := A.filter (fun x => 0 < x) with hAp
  set An := A.filter (fun x => x < 0) with hAn
  have hcard : A.card ≤ Ap.card + An.card + 1 := by
    have h1 : A ⊆ (Ap ∪ An) ∪ {0} := by
      intro x hx
      simp only [Ap, An, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le (Ap ∪ An) {0}
    have h4 := Finset.card_union_le Ap An
    simp only [Finset.card_singleton] at h3
    omega
  by_cases hc : An.card ≤ Ap.card
  · refine ⟨Ap, fun b hb => (Finset.mem_filter.mp hb).2, by omega, Finset.card_filter_le _ _, ?_, ?_⟩
    · exact Finset.card_le_card
        (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · exact Finset.card_le_card
        (Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · refine ⟨An.image (fun x => -x), ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have := (Finset.mem_filter.mp hx).2; omega
    · rw [Finset.card_image_of_injective _ neg_injective]; omega
    · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    · calc _ ≤ ((A + A).image (fun x => -x)).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
            exact Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add (Finset.mem_filter.mp hx).1
              (Finset.mem_filter.mp hy).1, by ring⟩
        _ ≤ _ := Finset.card_image_le
    · apply Finset.card_le_card
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      rw [neg_mul_neg]
      exact Finset.mul_mem_mul (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1

theorem solymosi_bound (K : ℝ) (hK : 0 < K) (A : Finset ℤ) (hA : 2 ≤ A.card)
    (hAA : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    1 / (8192 * K ^ 2) * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ) := by
  obtain ⟨B, hBpos, hBcard, hbn, hBadd, hBmul⟩ := reduce A
  have hk := key B hBpos
  set n := A.card with hn
  set b := B.card with hb
  set k' := Nat.log 2 n with hk'
  have h4 : n ≤ 4 * b := by omega
  have hnat : n ^ 4 ≤ 256 * ((A * A).card * (8 * (A + A).card ^ 2 * (k' + 1))) := by
    calc n ^ 4 ≤ (4 * b) ^ 4 := Nat.pow_le_pow_left h4 4
      _ = 256 * b ^ 4 := by ring
      _ ≤ 256 * ((B * B).card * (8 * (B + B).card ^ 2 * (Nat.log 2 b + 1))) :=
          Nat.mul_le_mul_left 256 hk
      _ ≤ 256 * ((A * A).card * (8 * (A + A).card ^ 2 * (k' + 1))) := by
          apply Nat.mul_le_mul_left 256
          exact Nat.mul_le_mul hBmul (Nat.mul_le_mul (Nat.mul_le_mul_left 8
            (Nat.pow_le_pow_left hBadd 2)) (Nat.add_le_add_right (Nat.log_mono_right hbn) 1))
  have hcast : (n:ℝ) ^ 4 ≤ 256 * (((A * A).card : ℝ) * (8 * ((A + A).card : ℝ) ^ 2 * ((k':ℝ) + 1))) := by
    exact_mod_cast hnat
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hA
  have hlog2 := Real.log_two_gt_d9
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlogpos : 0 < Real.log (n:ℝ) := by linarith
  have hkl : (k' : ℝ) + 1 ≤ 4 * Real.log n := by
    have h2k : (2:ℝ) ^ k' ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : (k':ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2k
    have h3 : (k':ℝ) * 0.6931471803 ≤ k' * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
    nlinarith
  have hS : ((A + A).card : ℝ) ≤ K * n := hAA
  have e1 : (n:ℝ) ^ 4 ≤ 256 * (((A * A).card : ℝ) * (8 * (K * n) ^ 2 * (4 * Real.log n))) := by
    refine hcast.trans ?_
    gcongr
  have main : (n:ℝ) ^ 2 ≤ ((A * A).card : ℝ) * (8192 * K ^ 2 * Real.log n) := by
    have hnpos : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
    have : (n:ℝ) ^ 2 * (n:ℝ) ^ 2 ≤ (n:ℝ) ^ 2 * (((A * A).card : ℝ) * (8192 * K ^ 2 * Real.log n)) := by
      calc (n:ℝ) ^ 2 * (n:ℝ) ^ 2 = (n:ℝ) ^ 4 := by ring
        _ ≤ _ := e1
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hnpos
  have : 1 / (8192 * K ^ 2) * (n:ℝ) ^ 2 = (n:ℝ) ^ 2 / (8192 * K ^ 2) := by ring
  rw [this, div_div, div_le_iff₀ (by positivity)]
  exact main

end Sub818

/-- The `variants.solymosi` statement (C = 1, no rpow). -/
theorem Submission.solymosi_variant : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  exact ⟨1 / (8192 * K ^ 2), by positivity, fun A hA hAA => Sub818.solymosi_bound K hK A hA hAA⟩

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  refine ⟨1, one_pos, 1 / (8192 * K ^ 2), by positivity, ?_⟩
  intro A hA hAA
  rw [Real.rpow_one]
  exact Sub818.solymosi_bound K hK A hA hAA
