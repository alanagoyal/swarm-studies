import FormalConjectures.ErdosProblems.«753»
open SimpleGraph Finset
open scoped BigOperators
namespace Palette753

private theorem bound {V : Type} [Fintype V] {G : SimpleGraph V} {m k : ℕ}
    (D : G.Coloring (Fin m)) (h : Fintype.card V * (m-1)^k < m^k) :
    G.listChromaticNumber ≤ k := by
  classical
  apply Nat.sInf_le
  change G.IsKChoosable k
  intro L hL
  let S := univ.biUnion L
  have hS (v : V) : L v ⊆ S := fun x hx => mem_biUnion.mpr ⟨v, mem_univ _, hx⟩
  let bad (v : V) : Finset (S → Fin m) := Fintype.piFinset fun x : S =>
    if x.val ∈ L v then univ.erase (D v) else univ
  have hc (v : V) : (bad v).card = (m-1)^k * m^(S.card-k) := by
    have h₁ : (univ.filter (fun x : S => x.val ∈ L v)).card = k := by
      change (S.attach.filter (fun x => x.val ∈ L v)).card = k
      rw [Finset.filter_attach (fun z : ℕ => z ∈ L v) S, card_map, card_attach, filter_mem_eq_inter,
        inter_eq_right.mpr (hS v), hL]
    have h₂ := @Finset.card_filter_add_card_filter_not _ (univ : Finset S)
      (fun x : S => x.val ∈ L v) _ _
    rw [h₁, card_univ, Fintype.card_coe] at h₂
    have h₃ : (univ.filter (fun x : S => x.val ∉ L v)).card = S.card-k := by omega
    dsimp only [bad]
    rw [Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    rw [h₁, h₃]
  by_cases hv : Nonempty V
  · have hk : k ≤ S.card := by
      simpa [hL] using card_le_card (hS hv.some)
    have hm : m > 0 := (D hv.some).pos
    have hu : (univ.biUnion bad).card < (univ : Finset (S → Fin m)).card := calc
      _ ≤ ∑ v : V, (bad v).card := card_biUnion_le
      _ = (Fintype.card V * (m-1)^k) * m^(S.card-k) := by simp [hc, mul_assoc]
      _ < m^k * m^(S.card-k) := Nat.mul_lt_mul_of_pos_right h (pow_pos hm _)
      _ = _ := by simp [← pow_add, Nat.add_sub_of_le hk]
    obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hu
    have good (v : V) : ∃ x : S, x.val ∈ L v ∧ f x = D v := by
      by_contra! H
      apply hf
      apply mem_biUnion.mpr
      refine ⟨v, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
      intro x
      by_cases hx : x.val ∈ L v <;> simp [hx, H x]
    choose x hx hfx using good
    refine ⟨Coloring.mk (fun v => (x v).val) ?_, hx⟩
    intro v w hvw he
    apply D.valid hvw
    rw [← hfx v, ← hfx w, Subtype.ext he]
  · exact ⟨Coloring.mk (fun _ => 0) (fun {v _} _ => (hv ⟨v⟩).elim),
        fun v => (hv ⟨v⟩).elim⟩
private theorem doublePow (m : ℕ) (hm : 2 ≤ m) : 2 * (m-1)^m ≤ m^m := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - 1 := by linarith
  have HB := one_add_mul_le_pow (a := 1 / ((m : ℝ)-1)) (by linarith [one_div_pos.mpr hpos] : -2 ≤ 1 / ((m : ℝ)-1)) m
  have he : 1 + 1 / ((m : ℝ)-1) = m / ((m : ℝ)-1) := by field_simp; ring
  have hh : (2 : ℝ) ≤ (m / ((m : ℝ)-1))^m := by
    rw [← he]
    apply le_trans _ HB
    have : 1 ≤ (m : ℝ) / (m-1) := (le_div_iff₀ hpos).mpr (by linarith)
    linarith [show (m : ℝ) * (1/(m-1)) = m/(m-1) by ring]
  rw [div_pow, le_div_iff₀ (pow_pos hpos m)] at hh
  exact_mod_cast (show (2 : ℝ) * ((m-1 : ℕ) : ℝ)^m ≤ (m : ℝ)^m by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; exact hh)

private theorem room (t : ℕ) (ht : 0 < t) :
    let m := 2^t
    let k := m*(2*t+1)
    (m*m)*(m-1)^k < m^k := by
  dsimp only
  let m := 2^t
  change m*m*(m-1)^(m*(2*t+1)) < m^(m*(2*t+1))
  have hm : 2 ≤ m := by
    change 2^1 ≤ 2^t
    exact Nat.pow_le_pow_right (by decide) ht
  have he : m*m < 2^(2*t+1) := by
    dsimp [m]
    rw [two_mul, pow_succ, pow_add]
    have : 0 < 2^t * 2^t := by positivity
    omega
  calc
    _ < 2^(2*t+1) * ((m-1)^m)^(2*t+1) := by
      rw [pow_mul]; exact Nat.mul_lt_mul_of_pos_right he (by exact pow_pos (pow_pos (by omega) _) _)
    _ = (2*(m-1)^m)^(2*t+1) := (mul_pow ..).symm
    _ ≤ (m^m)^(2*t+1) := Nat.pow_le_pow_left (doublePow m hm) _
    _ = _ := (pow_mul ..).symm
private theorem grid (t : ℕ) (ht : 0 < t) :
    let m := 2^t
    ∃ G : SimpleGraph (Fin (m*m)), G.listChromaticNumber + Gᶜ.listChromaticNumber ≤
      2 * (m*(2*t+1)) := by
  let m := 2^t
  let e : Fin (m*m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let G := (completeGraph (Fin m)).comap (fun v => (e v).1)
  have d : G.Coloring (Fin m) := Coloring.mk (fun v => (e v).1) (fun h => h)
  have d' : Gᶜ.Coloring (Fin m) := by
    apply Coloring.mk (fun v => (e v).2)
    intro v w hvw he
    obtain ⟨hne, hn⟩ := (compl_adj G v w).mp hvw
    apply hne
    apply e.injective
    apply Prod.ext _ he
    by_contra h
    exact hn h
  have H : Fintype.card (Fin (m*m)) * (m-1)^(m*(2*t+1)) < m^(m*(2*t+1)) := by
    simpa [m] using room t ht
  exact ⟨G, by simpa only [two_mul] using Nat.add_le_add (bound d H) (bound d' H)⟩
end Palette753
open Filter
theorem Submission.result : type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc, hall⟩
  let r := (2 : ℝ)^(2*c)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have ev : ∀ᶠ t : ℕ in atTop, (t : ℝ) / r^t < 1/6 := by
    simpa only [pow_one] using lim.eventually_lt_const (by norm_num : (0:ℝ) < 1/6)
  obtain ⟨t, ht1, ht2⟩ := ((eventually_ge_atTop 1).and ev).exists
  have ht : 0 < t := ht1
  have htR : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  have hh := (div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hr) t)).mp ht2
  have hfac : 2*(2*(t:ℝ)+1) ≤ r^t := by linarith
  let m := 2^t
  obtain ⟨G,hG⟩ := Palette753.grid t ht
  have hcontra := hall (m*m) (by dsimp [m]; positivity) G
  have hmR : 0 < (m : ℝ) := by dsimp [m]; positivity
  have he : (m:ℝ)^(2*c) = r^t := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat, r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hp : ((m:ℝ)*m)^(1/2+c:ℝ) = m*r^t := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_mul hmR.le]
    rw [show (2:ℝ)*(1/2+c) = 1+2*c by ring,
        Real.rpow_add hmR, Real.rpow_one, he]
  push_cast at hcontra
  rw [hp] at hcontra
  have hG' : (G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ) ≤
      2*((m:ℝ)*(2*(t:ℝ)+1)) := by exact_mod_cast hG
  nlinarith [mul_le_mul_of_nonneg_left hfac hmR.le]
