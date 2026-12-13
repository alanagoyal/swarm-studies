import FormalConjectures.ErdosProblems.«1008»
open SimpleGraph Finset

namespace Sub

lemma superset_count {α : Type} [DecidableEq α] (E F : Finset α) (hF : F ⊆ E) (k : ℕ) (hk : F.card ≤ k) :
    ((powersetCard k E).filter (fun S => F ⊆ S)).card = (E.card - F.card).choose (k - F.card) := by
  rw [← card_sdiff_of_subset hF, ← card_powersetCard]
  apply card_nbij' (fun S => S \ F) (fun T => T ∪ F)
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hS.1.1 le_rfl, ?_⟩
    rw [card_sdiff_of_subset hS.2, hS.1.2]
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨union_subset (hT.1.trans sdiff_subset) hF, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint, hT.2]
    · omega
    · exact disjoint_of_subset_left hT.1 sdiff_disjoint
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    simp [sdiff_union_of_subset hS.2]
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only
    rw [union_sdiff_right]
    exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hT.1 sdiff_disjoint)

lemma choose4_ineq (k m : ℕ) (hk : k ≤ m) : k.choose 4 * m ^ 4 ≤ k ^ 4 * m.choose 4 := by
  have h24 : ∀ n : ℕ, 24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
    intro n
    have := Nat.descFactorial_eq_factorial_mul_choose n 4
    simp [Nat.descFactorial_succ, Nat.factorial] at this
    rw [← this]; ring
  rcases Nat.lt_or_ge k 4 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 4 := ⟨k - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 4 := ⟨m - 4, by omega⟩
  have hab : a ≤ b := by omega
  suffices 24 * ((a+4).choose 4 * (b+4) ^ 4) ≤ 24 * ((a+4) ^ 4 * (b+4).choose 4) by omega
  have e1 : 24 * ((a+4).choose 4 * (b+4) ^ 4) =
      ((a+1)*(b+4)) * ((a+2)*(b+4)) * ((a+3)*(b+4)) * ((a+4)*(b+4)) := by
    rw [← mul_assoc, h24, show a+4-1 = a+3 by omega, show a+4-2 = a+2 by omega,
      show a+4-3 = a+1 by omega]; ring
  have e2 : 24 * ((a+4) ^ 4 * (b+4).choose 4) =
      ((a+4)*(b+1)) * ((a+4)*(b+2)) * ((a+4)*(b+3)) * ((a+4)*(b+4)) := by
    rw [mul_comm ((a+4)^4), ← mul_assoc, h24, show b+4-1 = b+3 by omega, show b+4-2 = b+2 by omega,
      show b+4-3 = b+1 by omega]; ring
  rw [e1, e2]
  have i1 : (a+1)*(b+4) ≤ (a+4)*(b+1) := by nlinarith
  have i2 : (a+2)*(b+4) ≤ (a+4)*(b+2) := by nlinarith
  have i3 : (a+3)*(b+4) ≤ (a+4)*(b+3) := by nlinarith
  gcongr

lemma cond_ok (b m k : ℕ) (hb : b ≤ 4 * m ^ 2) (hk : k ≤ m) (h8 : 4 ≤ k → 8 * k ^ 3 ≤ m ^ 2) :
    2 * b * k.choose 4 ≤ k * m.choose 4 := by
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · rw [Nat.choose_eq_zero_of_lt h4]; simp
  have h8' := h8 h4
  have hm0 : 0 < m := by omega
  have hm : 0 < m ^ 4 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hm
  have hc := choose4_ineq k m hk
  calc 2 * b * k.choose 4 * m ^ 4 ≤ 2 * (4 * m ^ 2) * k.choose 4 * m ^ 4 := by gcongr
    _ = 8 * m ^ 2 * (k.choose 4 * m ^ 4) := by ring
    _ ≤ 8 * m ^ 2 * (k ^ 4 * m.choose 4) := by gcongr
    _ = (8 * k ^ 3) * m ^ 2 * (k * m.choose 4) := by ring
    _ ≤ m ^ 2 * m ^ 2 * (k * m.choose 4) := by gcongr
    _ = k * m.choose 4 * m ^ 4 := by ring

lemma real_step (m h : ℕ) (H : m ^ 2 ≤ 512 * h ^ 3) :
    (1/8 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) ≤ h := by
  set x := (m : ℝ) ^ (2/3 : ℝ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hx : x ^ (3 : ℕ) = (m : ℝ) ^ (2 : ℕ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have H' : ((m : ℝ)) ^ 2 ≤ 512 * (h : ℝ) ^ 3 := by exact_mod_cast H
  by_contra hlt
  push_neg at hlt
  have h0 : (0 : ℝ) ≤ h := by positivity
  have := pow_lt_pow_left₀ hlt h0 (by norm_num : (3 : ℕ) ≠ 0)
  have e : ((1/8 : ℝ) * x) ^ 3 = x ^ 3 / 512 := by ring
  rw [e, hx] at this
  linarith

lemma choose_k (m : ℕ) : ∃ kk, kk ≤ m ∧ (4 ≤ kk → 8 * kk ^ 3 ≤ m ^ 2) ∧ m ^ 2 ≤ 64 * kk ^ 3 := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · exact ⟨0, by simp [h0]⟩
  have hspec : 8 * (Nat.findGreatest (fun k => 8 * k ^ 3 ≤ m ^ 2) m) ^ 3 ≤ m ^ 2 :=
    Nat.findGreatest_spec (P := fun k => 8 * k ^ 3 ≤ m ^ 2) (m := 0) (Nat.zero_le _)
      (show 8 * 0 ^ 3 ≤ m ^ 2 by simp)
  have hle : Nat.findGreatest (fun k => 8 * k ^ 3 ≤ m ^ 2) m ≤ m := Nat.findGreatest_le m
  have hnot0 : ∀ j, Nat.findGreatest (fun k => 8 * k ^ 3 ≤ m ^ 2) m < j → j ≤ m → ¬ 8 * j ^ 3 ≤ m ^ 2 :=
    fun j h1 h2 => Nat.findGreatest_is_greatest (P := fun k => 8 * k ^ 3 ≤ m ^ 2) h1 h2
  generalize Nat.findGreatest (fun k => 8 * k ^ 3 ≤ m ^ 2) m = k at hspec hle hnot0
  have hlt : k < m := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      rw [h] at hspec
      have : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hpos (by norm_num)
      have : 0 < m ^ 2 := by positivity
      omega
  have hnot : ¬ 8 * (k + 1) ^ 3 ≤ m ^ 2 := hnot0 (k + 1) (Nat.lt_succ_self k) (by omega)
  refine ⟨max k 1, max_le hle hpos, ?_, ?_⟩
  · intro h4
    have : max k 1 = k := by omega
    rw [this]; exact hspec
  · have h2 : k + 1 ≤ 2 * max k 1 := by omega
    have h3 : (k + 1) ^ 3 ≤ (2 * max k 1) ^ 3 := Nat.pow_le_pow_left h2 3
    have : (2 * max k 1) ^ 3 = 8 * (max k 1) ^ 3 := by ring
    omega

variable {V : Type} [Fintype V] [DecidableEq V]

def dist4 (t : V × V × V × V) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2

instance : DecidablePred (dist4 (V := V)) := fun t => by unfold dist4; infer_instance

def quad (t : V × V × V × V) : Finset (Sym2 V) :=
  {s(t.1, t.2.1), s(t.2.1, t.2.2.1), s(t.2.2.1, t.2.2.2), s(t.2.2.2, t.1)}

def bad (S : Finset (Sym2 V)) : Finset (V × V × V × V) :=
  Finset.univ.filter (fun t => dist4 t ∧ quad t ⊆ S)

omit [Fintype V] in
lemma quad_card (t : V × V × V × V) (h : dist4 t) : (quad t).card = 4 := by
  obtain ⟨a, b, c, d⟩ := t
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  unfold quad
  simp only
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · simp; tauto
  · simp; tauto
  · simp; tauto

lemma bad_mono {S T : Finset (Sym2 V)} (h : S ⊆ T) : bad S ⊆ bad T := by
  intro t ht
  simp only [bad, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨ht.1, ht.2.trans h⟩

lemma bad_eq_filter {S E : Finset (Sym2 V)} (h : S ⊆ E) :
    bad S = (bad E).filter (fun t => quad t ⊆ S) := by
  ext t; simp only [bad, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans h⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

lemma sum_bad (E : Finset (Sym2 V)) (k : ℕ) (hk : 4 ≤ k) :
    ∑ S ∈ powersetCard k E, (bad S).card = (bad E).card * (E.card - 4).choose (k - 4) := by
  calc ∑ S ∈ powersetCard k E, (bad S).card
      = ∑ S ∈ powersetCard k E, ∑ t ∈ bad E, if quad t ⊆ S then 1 else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [bad_eq_filter (mem_powersetCard.mp hS).1, card_filter]
    _ = ∑ t ∈ bad E, ∑ S ∈ powersetCard k E, if quad t ⊆ S then 1 else 0 := sum_comm
    _ = ∑ t ∈ bad E, (E.card - 4).choose (k - 4) := by
        apply sum_congr rfl
        intro t ht
        simp only [bad, mem_filter, mem_univ, true_and] at ht
        rw [← card_filter, superset_count E (quad t) ht.2 k (by rw [quad_card t ht.1]; exact hk),
          quad_card t ht.1]
    _ = _ := by rw [sum_const, smul_eq_mul]

lemma bad_card_le (E : Finset (Sym2 V)) : (bad E).card ≤ 4 * E.card ^ 2 := by
  set D := (univ : Finset (V × V)).filter (fun p => s(p.1, p.2) ∈ E) with hDdef
  have hD : D.card ≤ 2 * E.card := by
    calc D.card ≤ 2 * (D.image (fun p => s(p.1, p.2))).card := by
          apply card_le_mul_card_image
          intro b hb
          obtain ⟨p0, _, rfl⟩ := mem_image.mp hb
          calc (D.filter (fun p => s(p.1, p.2) = s(p0.1, p0.2))).card
              ≤ ({p0, p0.swap} : Finset (V × V)).card := by
                apply card_le_card
                intro p hp
                simp only [mem_filter, Sym2.eq_iff] at hp
                simp only [mem_insert, mem_singleton]
                rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact Prod.ext h1 h2
                · right; exact Prod.ext h1 h2
            _ ≤ 2 := card_le_two
      _ ≤ 2 * E.card := by
          gcongr
          intro e he
          obtain ⟨p, hp, rfl⟩ := mem_image.mp he
          exact (mem_filter.mp hp).2
  have hsub : (bad E).card ≤ (D ×ˢ D).card := by
    apply card_le_card_of_injOn (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
    · intro t ht
      simp only [bad, mem_coe, mem_filter, mem_univ, true_and] at ht
      simp only [mem_coe, mem_product, hDdef, mem_filter, mem_univ, true_and]
      exact ⟨ht.2 (by simp [quad]), ht.2 (by simp [quad])⟩
    · intro t1 _ t2 _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  rw [card_product] at hsub
  nlinarith

def prune (S : Finset (Sym2 V)) : Finset (Sym2 V) :=
  S \ (bad S).image (fun t => s(t.1, t.2.1))

lemma prune_sub (S : Finset (Sym2 V)) : prune S ⊆ S := sdiff_subset

lemma prune_card (S : Finset (Sym2 V)) : S.card ≤ (prune S).card + (bad S).card := by
  unfold prune
  calc S.card ≤ (S \ (bad S).image (fun t => s(t.1, t.2.1))).card
        + ((bad S).image (fun t => s(t.1, t.2.1))).card := card_le_card_sdiff_add_card
    _ ≤ _ := by gcongr; exact card_image_le

lemma prune_free (S : Finset (Sym2 V)) :
    (cycleGraph 4).Free (fromEdgeSet ((prune S : Finset (Sym2 V)) : Set (Sym2 V))) := by
  rintro ⟨f⟩
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → s(f i, f j) ∈ prune S := by
    intro i j hij
    have := f.toHom.map_adj hij
    rw [fromEdgeSet_adj] at this
    exact this.1
  have e01 := hadj 0 1 ((cycleGraph_adj (n := 2)).mpr (by decide))
  have e12 := hadj 1 2 ((cycleGraph_adj (n := 2)).mpr (by decide))
  have e23 := hadj 2 3 ((cycleGraph_adj (n := 2)).mpr (by decide))
  have e30 := hadj 3 0 ((cycleGraph_adj (n := 2)).mpr (by decide))
  have hinj := f.injective
  have hd : dist4 (f 0, f 1, f 2, f 3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> intro h <;> have := hinj h <;> revert this <;> decide
  have hmem : (f 0, f 1, f 2, f 3) ∈ bad (prune S) := by
    simp only [bad, mem_filter, mem_univ, true_and]
    refine ⟨hd, ?_⟩
    intro e he
    simp only [quad, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hmem' := bad_mono (prune_sub S) hmem
  have : s(f 0, f 1) ∈ (bad S).image (fun t => s(t.1, t.2.1)) := mem_image.mpr ⟨_, hmem', rfl⟩
  have h2 := e01
  simp only [prune, mem_sdiff] at h2
  exact h2.2 this

lemma exists_good (E : Finset (Sym2 V)) (k : ℕ) (hkE : k ≤ E.card)
    (hcond : 2 * (bad E).card * k.choose 4 ≤ k * E.card.choose 4) :
    ∃ S ⊆ E, k ≤ 2 * (prune S).card := by
  rcases Nat.lt_or_ge k 4 with h4 | h4
  · obtain ⟨S, hS⟩ := (powersetCard_nonempty (n := k) (s := E)).mpr hkE
    rw [mem_powersetCard] at hS
    refine ⟨S, hS.1, ?_⟩
    have hb : bad S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      simp only [bad, mem_filter, mem_univ, true_and] at ht
      have := card_le_card ht.2
      rw [quad_card t ht.1, hS.2] at this; omega
    have := prune_card S
    rw [hb, hS.2] at this
    simp at this
    omega
  · have hm4 : 0 < E.card.choose 4 := Nat.choose_pos (by omega)
    have hne : (powersetCard k E).Nonempty := (powersetCard_nonempty (n := k) (s := E)).mpr hkE
    have hsum : ∑ S ∈ powersetCard k E, 2 * (bad S).card * E.card.choose 4
        ≤ ∑ S ∈ powersetCard k E, k * E.card.choose 4 := by
      rw [← sum_mul, ← mul_sum, sum_bad E k h4, sum_const, card_powersetCard, smul_eq_mul]
      have := Nat.choose_mul (n := E.card) (k := k) (s := 4) h4
      calc 2 * ((bad E).card * (E.card - 4).choose (k - 4)) * E.card.choose 4
          = 2 * (bad E).card * (E.card.choose 4 * (E.card - 4).choose (k - 4)) := by ring
        _ = 2 * (bad E).card * (E.card.choose k * k.choose 4) := by rw [this]
        _ = E.card.choose k * (2 * (bad E).card * k.choose 4) := by ring
        _ ≤ E.card.choose k * (k * E.card.choose 4) := Nat.mul_le_mul_left _ hcond
    obtain ⟨S, hS, hle⟩ := exists_le_of_sum_le hne hsum
    rw [mem_powersetCard] at hS
    refine ⟨S, hS.1, ?_⟩
    have h1 := Nat.le_of_mul_le_mul_right hle hm4
    have := prune_card S
    rw [hS.2] at this
    omega

end Sub

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  refine ⟨1/8, by norm_num, ?_⟩
  intro V _ G
  classical
  obtain ⟨kk, hkm, hk8, hkbig⟩ := Sub.choose_k G.edgeFinset.card
  have hcond := Sub.cond_ok _ _ _ (Sub.bad_card_le G.edgeFinset) hkm hk8
  obtain ⟨S, hSE, hS⟩ := Sub.exists_good G.edgeFinset kk hkm hcond
  refine ⟨fromEdgeSet ((Sub.prune S : Finset (Sym2 V)) : Set (Sym2 V)), ?_, Sub.prune_free S, ?_⟩
  · intro v w hvw
    rw [fromEdgeSet_adj] at hvw
    have : s(v, w) ∈ G.edgeFinset := hSE (Sub.prune_sub S hvw.1)
    rwa [mem_edgeFinset, mem_edgeSet] at this
  · have hHe : (fromEdgeSet ((Sub.prune S : Finset (Sym2 V)) : Set (Sym2 V))).edgeSet
        = ((Sub.prune S : Finset (Sym2 V)) : Set (Sym2 V)) := by
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_diff, mem_coe]
      constructor
      · exact fun h => h.1
      · intro he
        refine ⟨he, ?_⟩
        have : e ∈ G.edgeSet := by
          have := hSE (Sub.prune_sub S he)
          rwa [mem_edgeFinset] at this
        exact G.not_isDiag_of_mem_edgeSet this
    rw [hHe, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset]
    apply Sub.real_step
    have h3 : kk ^ 3 ≤ (2 * (Sub.prune S).card) ^ 3 := Nat.pow_le_pow_left hS 3
    have : (2 * (Sub.prune S).card) ^ 3 = 8 * (Sub.prune S).card ^ 3 := by ring
    omega
