import FormalConjectures.ErdosProblems.«753»
open SimpleGraph Finset
namespace Birch2
theorem reserve {n m k : ℕ} {P : Type} [Fintype P] (hn : 0 < n)
    (f : Fin n → Fin m) (L : Fin n → Finset P) (hL : ∀ v, (L v).card = k)
    (hcount : n * (m-1)^k < m^k) :
    ∃ g : P → Fin m, ∀ v, ∃ x ∈ L v, g x = f v := by
  classical
  let bad (v : Fin n) : Finset (P → Fin m) := Fintype.piFinset (fun x =>
    if x ∈ L v then univ.erase (f v) else univ)
  have cardBad (v : Fin n) : (bad v).card = (m-1)^k * m^(Fintype.card P-k) := by
    dsimp [bad]
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Finset.prod_ite]
    have hs : univ.filter (fun x => x ∈ L v) = L v := by ext; simp
    have ht : univ.filter (fun x => x ∉ L v) = univ \ L v := by ext; simp
    simp [hs, ht, hL, card_sdiff_of_subset]
  let allBad := univ.biUnion bad
  have hbad : allBad.card ≤ n*((m-1)^k * m^(Fintype.card P-k)) := by
    calc
      _ ≤ ∑ v : Fin n, (bad v).card := card_biUnion_le
      _ = _ := by simp [cardBad]
  have hm : 0 < m := (f ⟨0,hn⟩).isLt |> (fun h => by omega)
  have hk : k ≤ Fintype.card P := by rw [← hL ⟨0,hn⟩]; exact card_le_univ _
  have hlt : allBad.card < (univ : Finset (P → Fin m)).card := by
    calc
      _ ≤ _ := hbad
      _ = (n*(m-1)^k)*m^(Fintype.card P-k) := by ring
      _ < m^k*m^(Fintype.card P-k) := Nat.mul_lt_mul_of_pos_right hcount (pow_pos hm _)
      _ = _ := by simp [← pow_add, Nat.add_sub_of_le hk]
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨g, fun v => ?_⟩
  by_contra! h
  apply hg
  refine mem_biUnion.mpr ⟨v, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro x
  split_ifs with hx
  · exact mem_erase.mpr ⟨h x hx, mem_univ _⟩
  · exact mem_univ _
end Birch2

open Finset Fintype SimpleGraph
namespace Maple
private theorem bern (a : ℕ) : ∀ k : ℕ, a^(k+1) + (k+1)*a^k ≤ (a+1)^(k+1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Nat.mul_le_mul_right (a+1) ih
    calc
      _ ≤ (a^(k+1) + (k+1)*a^k)*(a+1) := by
        simp only [pow_succ]
        ring_nf
        omega
      _ ≤ _ := by simpa only [← pow_succ] using hh

theorem doubling (q : ℕ) (hq : 0 < q) : 2*(q-1)^q ≤ q^q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.add_one_sub_one]
  calc
    2*a^(a+1) ≤ a^(a+1)+(a+1)*a^a := by rw [pow_succ]; nlinarith only [Nat.zero_le (a^a)]
    _ ≤ _ := bern a a

theorem count_parameters (t : ℕ) (ht : 0 < t) :
    let m := 2^t
    let k := m*(3*t)
    m^2 * (m-1)^k < m^k := by
  dsimp only
  let m : ℕ := 2^t
  change m^2 * (m-1)^(m*(3*t)) < m^(m*(3*t))
  have hm : 1 < m := by exact one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have hm2 : m^2 < 2^(3*t) := by
    dsimp [m]
    rw [← pow_mul]
    exact pow_lt_pow_right₀ (by decide) (by omega)
  rw [pow_mul (m-1) m (3*t), pow_mul m m (3*t)]
  calc
    _ < 2^(3*t) * ((m-1)^m)^(3*t) := by
      exact Nat.mul_lt_mul_of_pos_right hm2 (pow_pos (pow_pos (by omega : 0 < m-1) _) _)
    _ = (2 * (m-1)^m)^(3*t) := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left (doubling m (by omega)) _
private lemma linear_bound (x : ℝ) (hx : 1 < x) :
    ∃ t : ℕ, 0 < t ∧ 6*(t:ℝ) ≤ x^t := by
  obtain ⟨s, hs⟩ := exists_nat_gt (12/(x-1)^2)
  have hd : 0 < (x-1)^2 := by positivity
  have hs' : 12 < (s:ℝ)*(x-1)^2 := (div_lt_iff₀ hd).mp hs
  have hspos : 0 < s := by
    by_contra! h
    have : s = 0 := by omega
    norm_num [this] at hs'
  have bern (n : ℕ) : 1 + (n:ℝ)*(x-1) ≤ x^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have hm := mul_le_mul_of_nonneg_right ih (le_trans (by norm_num) hx.le)
      nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg (x-1))]
  refine ⟨s*2, by omega, ?_⟩
  have he : 0 ≤ (s:ℝ)*(x-1) := mul_nonneg (by positivity) (by linarith)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+(s:ℝ)*(x-1)) (bern s) 2
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hs'.le (show 0 ≤ (s:ℝ) by positivity)]

theorem palette_parameters (c : ℝ) (hc : 0 < c) :
    ∃ m k : ℕ, 1 < m ∧
      m^2 * (m-1)^k < m^k ∧
        2*(k:ℝ) ≤ ((m:ℝ)^2)^((1:ℝ)/2+c) := by
  let b : ℝ := (2:ℝ)^(2*c)
  obtain ⟨t, ht, hb⟩ := linear_bound b (Real.one_lt_rpow (by norm_num) (by positivity))
  let m : ℕ := 2^t
  refine ⟨m,m*(3*t), one_lt_pow₀ (by decide) (by omega), count_parameters t ht, ?_⟩
  have hm : 0 < (m:ℝ) := by dsimp [m]; positivity
  have hpow : b^t = (m:ℝ)^(2*c) := by
    dsimp [b,m]
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  calc
    2 * (↑(m*(3*t)) : ℝ) = (m:ℝ)*(6*(t:ℝ)) := by push_cast; ring
    _ ≤ (m:ℝ)*b^t := mul_le_mul_of_nonneg_left hb hm.le
    _ = ((m:ℝ)^2)^((1:ℝ)/2+c) := by
      rw [hpow, ← Real.rpow_natCast_mul hm.le]
      norm_cast
      rw [show (2:ℝ)*((1:ℝ)/2+c) = 1+2*c by ring, Real.rpow_add hm, Real.rpow_one]
private theorem squareGraph (m : ℕ) :
    ∃ G : SimpleGraph (Fin (m*m)), G.Colorable m ∧ Gᶜ.Colorable m := by
  let e : Fin (m*m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  let G : SimpleGraph (Fin (m*m)) := (⊤ : SimpleGraph (Fin m)).comap (fun v => (e v).1)
  refine ⟨G, ⟨Coloring.mk (fun v => (e v).1) ?_⟩, ⟨Coloring.mk (fun v => (e v).2) ?_⟩⟩
  · intro u v h
    exact h
  · intro u v h huv
    have hh : u ≠ v ∧ ¬ (e u).1 ≠ (e v).1 := h
    exact hh.1 (e.injective (Prod.ext (not_not.mp hh.2) huv))
theorem reduction
    (H : ∀ (n m k : ℕ) (G : SimpleGraph (Fin n)),
      0 < n → G.Colorable m → n*(m-1)^k < m^k → listChromaticNumber G ≤ k) :
    type_of% @Erdos753.erdos_753 := by
  rintro ⟨c,hc,h⟩
  obtain ⟨m,k,hm,hcount,hsize⟩ := palette_parameters c hc
  obtain ⟨G,hG,hC⟩ := squareGraph m
  have hpos : 0 < m*m := Nat.mul_pos (by omega) (by omega)
  rw [pow_two] at hcount
  have h1 := H (m*m) m k G hpos hG hcount
  have h2 := H (m*m) m k Gᶜ hpos hC hcount
  have hsum : (listChromaticNumber G:ℝ) + (listChromaticNumber Gᶜ:ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show listChromaticNumber G + listChromaticNumber Gᶜ ≤ 2*k by omega)
  have he := h (m*m) hpos G
  push_cast at he
  rw [pow_two] at hsize
  linarith
end Maple

namespace Maple3
open SimpleGraph Finset
theorem listBound (n m k : ℕ) (G : SimpleGraph (Fin n))
    (hn : 0 < n) (hf : G.Colorable m) (hc : n*(m-1)^k < m^k) :
    listChromaticNumber G ≤ k := by
  classical
  obtain ⟨f⟩ := hf
  apply Nat.sInf_le
  intro L hL
  let P := univ.biUnion L
  let emb (v : Fin n) : ↥(L v) ↪ ↥P := {
    toFun := fun t => ⟨t.val, mem_biUnion.mpr ⟨v, mem_univ _, t.property⟩⟩
    inj' := by
      intro a b h
      apply Subtype.ext
      have h2 := congrArg Subtype.val h
      simpa using h2 }
  let S (v : Fin n) := (L v).attach.map (emb v)
  obtain ⟨g, hg⟩ := Birch2.reserve hn f S (by intro v; simp [S, hL]) hc
  choose a ha hga using hg
  refine ⟨Coloring.mk (fun v => (a v).val) ?_, ?_⟩
  · intro u v h he
    apply f.valid h
    exact (hga u).symm.trans ((congrArg g (Subtype.ext he)).trans (hga v))
  · intro v
    obtain ⟨t, _, ht⟩ := mem_map.mp (ha v)
    change (a v).val ∈ L v
    rw [← ht]
    exact t.property
end Maple3
theorem Submission.result : type_of% @Erdos753.erdos_753 := Maple.reduction Maple3.listBound