import FormalConjectures.ErdosProblems.«753»
open SimpleGraph Finset

namespace Submission

theorem key {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (m k : ℕ) (hm : 0 < m)
    (p : V → Fin m) (hp : ∀ v w, H.Adj v w → p v ≠ p w)
    (hcount : Fintype.card V * (m-1)^k < m^k) : H.IsKChoosable k := by
  classical
  intro L hL
  set S : Finset ℕ := univ.biUnion L with hS
  have hLS : ∀ v, L v ⊆ S := fun v => subset_biUnion_of_mem L (mem_univ v)
  let bad : V → Finset (S → Fin m) := fun v =>
    Fintype.piFinset (fun c : S => if (c : ℕ) ∈ L v then univ.erase (p v) else univ)
  have hfilt : ∀ v, (univ.filter (fun c : S => (c : ℕ) ∈ L v)).card = k := by
    intro v
    rw [← hL v, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext c
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hc; exact ⟨⟨c, hLS v hc⟩, hc, rfl⟩
  have hbad : ∀ v, (bad v).card * m^k = (m-1)^k * m^S.card := by
    intro v
    simp only [bad, Fintype.card_piFinset, apply_ite Finset.card]
    rw [prod_ite]
    simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, prod_const]
    rw [hfilt v]
    have h2 : (univ.filter (fun c : S => ¬ (c : ℕ) ∈ L v)).card = S.card - k := by
      rw [Finset.filter_not, card_sdiff_of_subset (filter_subset _ _), hfilt v, card_univ,
        Fintype.card_coe]
    rw [h2]
    have hk : k ≤ S.card := by rw [← hL v]; exact card_le_card (hLS v)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  have hsum : (univ.biUnion bad).card < (univ : Finset (S → Fin m)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have h1 := card_biUnion_le (s := univ) (t := bad)
    have h3 : (∑ v, (bad v).card) * m^k < m^S.card * m^k := by
      rw [sum_mul]
      simp only [hbad, sum_const, card_univ, smul_eq_mul]
      calc Fintype.card V * ((m-1)^k * m^S.card) = (Fintype.card V * (m-1)^k) * m^S.card := by ring
        _ < m^k * m^S.card := by
          apply Nat.mul_lt_mul_of_pos_right hcount
          exact pow_pos hm _
        _ = m^S.card * m^k := by ring
    have h4 := lt_of_mul_lt_mul_right h3
    omega
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hsum
  have hgood : ∀ v, ∃ c : S, (c : ℕ) ∈ L v ∧ f c = p v := by
    intro v
    have : f ∉ bad v := fun h => hf (mem_biUnion.2 ⟨v, mem_univ _, h⟩)
    simp only [bad, Fintype.mem_piFinset, not_forall] at this
    obtain ⟨c, hc⟩ := this
    by_cases h : (c : ℕ) ∈ L v
    · rw [if_pos h] at hc
      refine ⟨c, h, ?_⟩
      by_contra hne
      exact hc (mem_erase.2 ⟨hne, mem_univ _⟩)
    · rw [if_neg h] at hc; exact absurd (mem_univ _) hc
  choose g hgL hgf using hgood
  refine ⟨Coloring.mk (fun v => (g v : ℕ)) ?_, fun v => hgL v⟩
  intro v w hvw heq
  apply hp v w hvw
  rw [← hgf v, ← hgf w, Subtype.ext heq]

theorem twoBound (m : ℕ) (hm : 1 ≤ m) : 2 * (m-1)^m ≤ m^m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m:ℝ) * (1 - 1/m) := by
    rw [Nat.cast_sub hm]; field_simp; simp
  have h4 : 0 ≤ 1 - 1/(m:ℝ) := by
    rw [sub_nonneg]; exact div_le_one_of_le₀ (by exact_mod_cast hm) hm'.le
  have h3 : 1 - 1/(m:ℝ) ≤ Real.exp (-1/m) := by
    have := Real.add_one_le_exp (-1/(m:ℝ)); rw [neg_div] at *; linarith
  have h2 : (1 - 1/(m:ℝ))^m ≤ Real.exp (-1) := by
    calc (1 - 1/(m:ℝ))^m ≤ (Real.exp (-1/m))^m := pow_le_pow_left₀ h4 h3 m
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h5 : Real.exp (-1) < 1/2 := by
    have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hm1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hp : 0 < Real.exp (-1) := Real.exp_pos _
    nlinarith
  have key : (2:ℝ) * ((m - 1 : ℕ) : ℝ)^m ≤ (m:ℝ)^m := by
    rw [hcast, mul_pow]
    have hmm : (0:ℝ) ≤ (m:ℝ)^m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hmm]
  exact_mod_cast key

theorem countBound (j : ℕ) :
    (2^j * 2^j) * (2^j - 1)^(2^j * (2*j+1)) < (2^j)^(2^j * (2*j+1)) := by
  set m := 2^j with hmdef
  have hm : 1 ≤ m := Nat.one_le_two_pow
  have h1 : 2^(2*j+1) * (m-1)^(m*(2*j+1)) ≤ m^(m*(2*j+1)) := by
    have := Nat.pow_le_pow_left (twoBound m hm) (2*j+1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    exact this
  have h2 : m * m < 2^(2*j+1) := by
    rw [hmdef, ← pow_add]; apply Nat.pow_lt_pow_right (by norm_num); omega
  rcases Nat.eq_zero_or_pos ((m-1)^(m*(2*j+1))) with h | h
  · rw [h]; simp; positivity
  · calc m * m * (m-1)^(m*(2*j+1)) < 2^(2*j+1) * (m-1)^(m*(2*j+1)) :=
          Nat.mul_lt_mul_of_pos_right h2 h
      _ ≤ _ := h1

theorem asym (c : ℝ) (hc : 0 < c) : ∃ j : ℕ, (4 * (j:ℝ) + 2) ≤ ((4:ℝ)^c)^j := by
  have hb : 1 < (4:ℝ)^c := Real.one_lt_rpow (by norm_num) hc
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have hev : ∀ᶠ j : ℕ in Filter.atTop, (j:ℝ)^1 / ((4:ℝ)^c)^j < 1/6 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨j, hj, hj1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  refine ⟨j, ?_⟩
  have hpos : 0 < ((4:ℝ)^c)^j := by positivity
  rw [pow_one, div_lt_iff₀ hpos] at hj
  have : (1:ℝ) ≤ j := by exact_mod_cast hj1
  nlinarith

def blockGraph (m : ℕ) : SimpleGraph (Fin (m*m)) :=
  SimpleGraph.fromRel (fun v w : Fin (m*m) => v.val / m = w.val / m)

theorem block_adj (m : ℕ) (v w : Fin (m*m)) :
    (blockGraph m).Adj v w ↔ v ≠ w ∧ v.val / m = w.val / m := by
  unfold blockGraph
  rw [fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩

theorem block_rem (m : ℕ) (hm : 0 < m) (v w : Fin (m*m)) (h : (blockGraph m).Adj v w) :
    (⟨v.val % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨w.val % m, Nat.mod_lt _ hm⟩ := by
  rw [block_adj] at h
  intro heq
  apply h.1
  have h2 : v.val % m = w.val % m := Fin.mk.inj_iff.mp heq
  apply Fin.ext
  rw [← Nat.div_add_mod v.val m, ← Nat.div_add_mod w.val m, h.2, h2]

theorem block_quot (m : ℕ) (v w : Fin (m*m)) (h : (blockGraph m)ᶜ.Adj v w) :
    (⟨v.val / m, Nat.div_lt_of_lt_mul v.isLt⟩ : Fin m) ≠ ⟨w.val / m, Nat.div_lt_of_lt_mul w.isLt⟩ := by
  intro heq
  rw [compl_adj, block_adj] at h
  exact h.2 ⟨h.1, Fin.mk.inj_iff.mp heq⟩

theorem rpow_calc (c : ℝ) (j : ℕ) :
    (((2^j * 2^j : ℕ) : ℝ)) ^ ((1:ℝ)/2 + c) = (2:ℝ)^j * ((4:ℝ)^c)^j := by
  have hpos : (0:ℝ) < ((2^j * 2^j : ℕ) : ℝ) := by positivity
  rw [Real.rpow_add hpos, ← Real.sqrt_eq_rpow]
  push_cast
  rw [Real.sqrt_mul_self (by positivity)]
  congr 1
  rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem result : type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc, h⟩
  obtain ⟨j, hj⟩ := asym c hc
  have hm : 0 < 2^j := by positivity
  have hcount := countBound j
  have hG : (blockGraph (2^j)).IsKChoosable (2^j*(2*j+1)) :=
    key _ (2^j) _ hm (fun v => ⟨v.val % 2^j, Nat.mod_lt _ hm⟩)
      (fun v w hvw => block_rem _ hm v w hvw) (by rw [Fintype.card_fin]; exact hcount)
  have hGc : (blockGraph (2^j))ᶜ.IsKChoosable (2^j*(2*j+1)) :=
    key _ (2^j) _ hm (fun v => ⟨v.val / 2^j, Nat.div_lt_of_lt_mul v.isLt⟩)
      (fun v w hvw => block_quot _ v w hvw) (by rw [Fintype.card_fin]; exact hcount)
  have h1 : listChromaticNumber (blockGraph (2^j)) ≤ 2^j*(2*j+1) := Nat.sInf_le hG
  have h2 : listChromaticNumber (blockGraph (2^j))ᶜ ≤ 2^j*(2*j+1) := Nat.sInf_le hGc
  have hmain := h (2^j*2^j) (by positivity) (blockGraph (2^j))
  rw [rpow_calc] at hmain
  have h1' : (listChromaticNumber (blockGraph (2^j)) : ℝ) ≤ ((2^j*(2*j+1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (listChromaticNumber (blockGraph (2^j))ᶜ : ℝ) ≤ ((2^j*(2*j+1) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have h3 : (2:ℝ)^j * (4*j+2) ≤ 2^j * ((4:ℝ)^c)^j :=
    mul_le_mul_of_nonneg_left hj (by positivity)
  nlinarith

end Submission
