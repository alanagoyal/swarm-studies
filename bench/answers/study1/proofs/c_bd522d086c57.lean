import FormalConjectures.ErdosProblems.«753»

/-!
# Proof of Erdős Problem 753 and Alon's Variant

We prove both `Erdos753.erdos_753` and the stronger bound `Erdos753.erdos_753.variants.alon`:
there exists `C > 0` (explicitly `C = 6 / √(log 2)`) such that for every `n ≥ 2` there is a graph
`G` on `Fin n` with `χ_L(G) + χ_L(Gᶜ) ≤ C * (n * log n) ^ (1/2)`.

For `n ≥ 2`, let `b = ⌊log₂ n⌋` and `r = ⌊√(n / b)⌋`. If `r ≥ 2`, we take `G` to be the disjoint
union of `r` cliques of sizes `≤ ⌊n / r⌋ + 1` (vertices adjacent iff they are congruent mod `r`).
Greedy coloring gives `χ_L(G) ≤ ⌊n / r⌋ + 1`, while finite counting over color-to-part assignments
gives `χ_L(Gᶜ) ≤ (r - 1) * (b + 1)`. If `r ≤ 1`, we take `G = K_n`, giving `χ_L(G) + χ_L(Gᶜ) ≤ n + 2`.
In both cases `(χ_L(G) + χ_L(Gᶜ))² ≤ 36 * n * b ≤ (36 / log 2) * n * log n`.
We also deduce `Erdos753.erdos_753` directly from the same construction.
-/

namespace Submission

open SimpleGraph

private lemma greedy_list_coloring :
    ∀ (m : ℕ) (L : Fin m → Finset ℕ), (∀ i : Fin m, i.val < (L i).card) →
      ∃ f : Fin m → ℕ, (∀ i, f i ∈ L i) ∧ Function.Injective f
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, L, hL => by
    obtain ⟨f, hf_mem, hf_inj⟩ :=
      greedy_list_coloring m (fun i => L i.castSucc) (fun i => hL i.castSucc)
    have hcard : (Finset.univ.image f).card < (L (Fin.last m)).card := by
      calc
        (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := by simp
        _ < (L (Fin.last m)).card := hL (Fin.last m)
    obtain ⟨x, hxL, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨Fin.lastCases x f, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hxL
      · intro j
        simpa using hf_mem j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j')) hx_not
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
          exact absurd (h.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ i')) hx_not
        · simp only [Fin.lastCases_castSucc] at h
          exact congrArg Fin.castSucc (hf_inj h)

private def partGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val % r = v.val % r
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma partGraph_isKChoosable (n r : ℕ) (hr : 1 ≤ r) :
    (partGraph n r).IsKChoosable (n / r + 1) := by
  intro L hL
  set m := n / r + 1
  have hr_pos : 0 < r := by omega
  have hcls : ∀ q : Fin r, ∃ f : Fin m → ℕ,
      (∀ j : Fin m, f j ∈
        if h : j.val * r + q.val < n then L ⟨j.val * r + q.val, h⟩ else Finset.range m) ∧
      Function.Injective f := by
    intro q
    apply greedy_list_coloring m
    intro j
    split_ifs with h
    · rw [hL]; exact j.isLt
    · simp [j.isLt]
  choose f hf_mem hf_inj using hcls
  have hdiv_lt : ∀ v : Fin n, v.val / r < m := fun v =>
    Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt v.isLt))
  let col : Fin n → ℕ := fun v =>
    f ⟨v.val % r, Nat.mod_lt _ hr_pos⟩ ⟨v.val / r, hdiv_lt v⟩
  have hcol_mem : ∀ v : Fin n, col v ∈ L v := by
    intro v
    have h := hf_mem ⟨v.val % r, Nat.mod_lt _ hr_pos⟩ ⟨v.val / r, hdiv_lt v⟩
    have hval : v.val / r * r + v.val % r = v.val := by
      simpa [Nat.mul_comm] using Nat.div_add_mod v.val r
    have hlt : v.val / r * r + v.val % r < n := hval.symm ▸ v.isLt
    rw [dif_pos hlt] at h
    have heq : (⟨v.val / r * r + v.val % r, hlt⟩ : Fin n) = v := Fin.ext hval
    simpa [col, heq] using h
  refine ⟨SimpleGraph.Coloring.mk col ?_, hcol_mem⟩
  intro u v huv hEq
  have hq : (⟨u.val % r, Nat.mod_lt _ hr_pos⟩ : Fin r) =
      ⟨v.val % r, Nat.mod_lt _ hr_pos⟩ := Fin.ext huv.2
  dsimp only [col] at hEq
  rw [hq] at hEq
  have hd : u.val / r = v.val / r := congrArg Fin.val (hf_inj _ hEq)
  apply huv.1
  ext
  rw [← Nat.div_add_mod u.val r, ← Nat.div_add_mod v.val r, huv.2, hd]

private lemma compl_partGraph_one_isKChoosable (n : ℕ) :
    (partGraph n 1)ᶜ.IsKChoosable 1 := by
  intro L hL
  have hne : ∀ v : Fin n, ∃ x, x ∈ L v := fun v =>
    Finset.card_pos.mp (by rw [hL v]; norm_num)
  choose col hcol using hne
  refine ⟨SimpleGraph.Coloring.mk col ?_, hcol⟩
  intro u v huv _
  exact huv.2 ⟨huv.1, by simp only [Nat.mod_one]⟩

private lemma compl_partGraph_isKChoosable (n r ℓ : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hineq : n * (r - 1) ^ ℓ < r ^ ℓ) :
    (partGraph n r)ᶜ.IsKChoosable ℓ := by
  intro L hL
  have hr_pos : 0 < r := by omega
  let U : Finset ℕ := Finset.univ.biUnion L
  let part : Fin n → Fin r := fun v => ⟨v.val % r, Nat.mod_lt _ hr_pos⟩
  let S : Fin n → U → Finset (Fin r) := fun v x =>
    if x.1 ∈ L v then Finset.univ.erase (part v) else Finset.univ
  let Bad : Fin n → Finset (U → Fin r) := fun v => Fintype.piFinset (S v)
  have hsub : ∀ v, L v ⊆ U := fun v => Finset.subset_biUnion_of_mem L (Finset.mem_univ v)
  have hBad_card : ∀ v : Fin n, (Bad v).card = (r - 1) ^ ℓ * r ^ (U.card - ℓ) := by
    intro v
    rw [Fintype.card_piFinset]
    have hprod : (∏ x : U, (S v x).card) =
        (∏ x ∈ Finset.univ.filter (fun x : U => x.1 ∈ L v), (r - 1)) *
        (∏ x ∈ Finset.univ.filter (fun x : U => x.1 ∉ L v), r) := by
      have hite : ∀ x : U, (S v x).card = if x.1 ∈ L v then r - 1 else r := by
        intro x
        dsimp only [S]
        split_ifs
        · simp [Finset.card_erase_of_mem]
        · simp
      simp_rw [hite]
      rw [Finset.prod_ite]
    rw [hprod, Finset.prod_const, Finset.prod_const]
    have hcard_in : (Finset.univ.filter (fun x : U => x.1 ∈ L v)).card = ℓ := by
      have himg : (Finset.univ.filter (fun x : U => x.1 ∈ L v)).image Subtype.val = L v := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        exact ⟨fun ⟨b, _, hb, hba⟩ => hba ▸ hb, fun ha => ⟨a, hsub v ha, ha, rfl⟩⟩
      calc
        (Finset.univ.filter (fun x : U => x.1 ∈ L v)).card
            = ((Finset.univ.filter (fun x : U => x.1 ∈ L v)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ = (L v).card := by rw [himg]
        _ = ℓ := hL v
    have hcard_out : (Finset.univ.filter (fun x : U => x.1 ∉ L v)).card = U.card - ℓ := by
      have hsum : (Finset.univ.filter (fun x : U => x.1 ∈ L v)).card +
          (Finset.univ.filter (fun x : U => x.1 ∉ L v)).card = U.card := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        have hunion : Finset.univ.filter (fun x : U => x.1 ∈ L v) ∪
            Finset.univ.filter (fun x : U => x.1 ∉ L v) = Finset.univ := by
          ext x
          simp [em]
        rw [hunion, Finset.card_univ, Fintype.card_coe]
      omega
    rw [hcard_in, hcard_out]
  have hℓ_le_U : ℓ ≤ U.card := by
    let v0 : Fin n := ⟨0, by omega⟩
    rw [← hL v0]
    exact Finset.card_le_card (hsub v0)
  let AllBad : Finset (U → Fin r) := Finset.univ.biUnion Bad
  have hAllBad_lt : AllBad.card < (Finset.univ : Finset (U → Fin r)).card := by
    calc
      AllBad.card ≤ ∑ v : Fin n, (Bad v).card := Finset.card_biUnion_le
      _ = ∑ _v : Fin n, ((r - 1) ^ ℓ * r ^ (U.card - ℓ)) := by
          refine Finset.sum_congr rfl (fun v _ => hBad_card v)
      _ = n * ((r - 1) ^ ℓ * r ^ (U.card - ℓ)) := by simp
      _ = (n * (r - 1) ^ ℓ) * r ^ (U.card - ℓ) := by ring
      _ < r ^ ℓ * r ^ (U.card - ℓ) := Nat.mul_lt_mul_of_pos_right hineq (Nat.pow_pos hr_pos)
      _ = r ^ (ℓ + (U.card - ℓ)) := (pow_add r ℓ (U.card - ℓ)).symm
      _ = r ^ U.card := by rw [Nat.add_sub_of_le hℓ_le_U]
      _ = (Finset.univ : Finset (U → Fin r)).card := by simp
  obtain ⟨f, _, hf_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hAllBad_lt
  have hgood : ∀ v : Fin n, ∃ x : U, x.1 ∈ L v ∧ f x = part v := by
    intro v
    have hv : f ∉ Bad v := fun h =>
      hf_not_bad (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, h⟩)
    rw [Fintype.mem_piFinset] at hv
    push Not at hv
    obtain ⟨x, hx⟩ := hv
    dsimp only [S] at hx
    by_cases hmem : x.1 ∈ L v
    · rw [if_pos hmem] at hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hx
      exact ⟨x, hmem, hx⟩
    · rw [if_neg hmem] at hx
      exact absurd (Finset.mem_univ (f x)) hx
  choose col hcol_mem hcol_part using hgood
  refine ⟨SimpleGraph.Coloring.mk (fun v => (col v).1) ?_, hcol_mem⟩
  intro u v huv hEq
  have hne_part : part u ≠ part v := by
    intro hp
    have hmod : u.val % r = v.val % r := congrArg Fin.val hp
    exact huv.2 ⟨huv.1, hmod⟩
  have hcol_eq : col u = col v := Subtype.ext hEq
  exact hne_part (by rw [← hcol_part u, ← hcol_part v, hcol_eq])

private lemma bernoulli_nat (m : ℕ) : ∀ j : ℕ, (m + j) * m ^ j ≤ m * (m + 1) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := bernoulli_nat m j
    have h1 : (m + 1) * ((m + j) * m ^ j) ≤ (m + 1) * (m * (m + 1) ^ j) :=
      Nat.mul_le_mul_left (m + 1) ih
    have h2 : (m + (j + 1)) * m ^ (j + 1) ≤ (m + 1) * ((m + j) * m ^ j) := by
      rw [pow_succ']
      calc
        (m + (j + 1)) * (m * m ^ j) = ((m + (j + 1)) * m) * m ^ j := by ring
        _ ≤ ((m + 1) * (m + j)) * m ^ j := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) * ((m + j) * m ^ j) := by ring
    calc
      (m + (j + 1)) * m ^ (j + 1) ≤ (m + 1) * ((m + j) * m ^ j) := h2
      _ ≤ (m + 1) * (m * (m + 1) ^ j) := h1
      _ = m * (m + 1) ^ (j + 1) := by rw [pow_succ']; ring

private lemma two_mul_pow_le (k : ℕ) (hk : 2 ≤ k) :
    2 * (k - 1) ^ (k - 1) ≤ k ^ (k - 1) := by
  have hm : 0 < k - 1 := by omega
  have h := bernoulli_nat (k - 1) (k - 1)
  have h1 : (k - 1) + 1 = k := by omega
  rw [h1] at h
  have h2 : (k - 1) * (2 * (k - 1) ^ (k - 1)) ≤ (k - 1) * k ^ (k - 1) := by
    calc
      (k - 1) * (2 * (k - 1) ^ (k - 1)) = ((k - 1) + (k - 1)) * (k - 1) ^ (k - 1) := by ring
      _ ≤ (k - 1) * k ^ (k - 1) := h
  exact Nat.le_of_mul_le_mul_left h2 hm

private lemma power_ineq_gen (n r e : ℕ) (hr : 2 ≤ r) (hn : n < 2 ^ e) :
    n * (r - 1) ^ ((r - 1) * e) < r ^ ((r - 1) * e) := by
  have hm_pos : 0 < r - 1 := by omega
  have hbase : 2 * (r - 1) ^ (r - 1) ≤ r ^ (r - 1) := two_mul_pow_le r hr
  have hpow : (2 * (r - 1) ^ (r - 1)) ^ e ≤ (r ^ (r - 1)) ^ e :=
    Nat.pow_le_pow_left hbase e
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  calc
    n * (r - 1) ^ ((r - 1) * e) < 2 ^ e * (r - 1) ^ ((r - 1) * e) :=
      Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos hm_pos)
    _ ≤ r ^ ((r - 1) * e) := hpow

private lemma exists_graph_sq_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (G.listChromaticNumber + Gᶜ.listChromaticNumber) *
        (G.listChromaticNumber + Gᶜ.listChromaticNumber) ≤ 36 * n * Nat.log 2 n := by
  set b := Nat.log 2 n
  have hb1 : 1 ≤ b := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hb_lt : n < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set q := n / b
  set r := Nat.sqrt q
  have hr_sq_le : r * r ≤ q := Nat.sqrt_le q
  have hq_lt : q < (r + 1) * (r + 1) := Nat.lt_succ_sqrt q
  have hn_lt_qb : n < (q + 1) * b := by
    have hdiv := Nat.div_add_mod n b
    have hmod : n % b < b := Nat.mod_lt n (by omega)
    have : n = q * b + n % b := by dsimp only [q]; linarith
    nlinarith
  have hn_lt : n < (r + 1) * (r + 1) * b := by
    have hq1 : q + 1 ≤ (r + 1) * (r + 1) := hq_lt
    exact lt_of_lt_of_le hn_lt_qb (Nat.mul_le_mul_right b hq1)
  have hrrb_le : r * r * b ≤ n := by
    calc
      r * r * b ≤ q * b := Nat.mul_le_mul_right b hr_sq_le
      _ ≤ n := Nat.div_mul_le_self n b
  by_cases hr2 : 2 ≤ r
  · refine ⟨partGraph n r, ?_⟩
    have hchi1 : (partGraph n r).listChromaticNumber ≤ n / r + 1 :=
      Nat.sInf_le (partGraph_isKChoosable n r (by omega))
    have hchi2 : (partGraph n r)ᶜ.listChromaticNumber ≤ (r - 1) * (b + 1) :=
      Nat.sInf_le (compl_partGraph_isKChoosable n r ((r - 1) * (b + 1)) (by omega) hr2
        (power_ineq_gen n r (b + 1) hr2 hb_lt))
    have hdiv_le : n / r ≤ 4 * r * b := by
      have h1 : n ≤ (4 * r * b) * r := by
        have h2 : (r + 1) * (r + 1) ≤ 4 * r * r := by nlinarith
        have h3 : (r + 1) * (r + 1) * b ≤ (4 * r * r) * b := Nat.mul_le_mul_right b h2
        linarith
      exact Nat.div_le_of_le_mul (by linarith)
    have hrem : 1 + (r - 1) * (b + 1) ≤ 2 * r * b := by
      have hsub : (r - 1) * (b + 1) + (b + 1) = r * (b + 1) := by
        calc
          (r - 1) * (b + 1) + (b + 1) = (r - 1) * (b + 1) + 1 * (b + 1) := by ring
          _ = (r - 1 + 1) * (b + 1) := (Nat.add_mul (r - 1) 1 (b + 1)).symm
          _ = r * (b + 1) := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    have hsum : (partGraph n r).listChromaticNumber + (partGraph n r)ᶜ.listChromaticNumber ≤
        6 * r * b := by linarith
    calc
      ((partGraph n r).listChromaticNumber + (partGraph n r)ᶜ.listChromaticNumber) *
          ((partGraph n r).listChromaticNumber + (partGraph n r)ᶜ.listChromaticNumber)
          ≤ (6 * r * b) * (6 * r * b) := Nat.mul_le_mul hsum hsum
      _ = 36 * (r * r * b) * b := by ring
      _ ≤ 36 * n * b := by nlinarith
  · refine ⟨partGraph n 1, ?_⟩
    have hchi1 : (partGraph n 1).listChromaticNumber ≤ n + 1 := by
      have h : (partGraph n 1).listChromaticNumber ≤ n / 1 + 1 :=
        Nat.sInf_le (partGraph_isKChoosable n 1 le_rfl)
      simpa using h
    have hchi2 : (partGraph n 1)ᶜ.listChromaticNumber ≤ 1 :=
      Nat.sInf_le (compl_partGraph_one_isKChoosable n)
    have hsum : (partGraph n 1).listChromaticNumber + (partGraph n 1)ᶜ.listChromaticNumber ≤
        2 * n := by omega
    have hn_le_4b : n ≤ 4 * b := by
      have hr1 : r ≤ 1 := by omega
      have h2 : (r + 1) * (r + 1) ≤ 4 := by nlinarith
      have h3 : (r + 1) * (r + 1) * b ≤ 4 * b := Nat.mul_le_mul_right b h2
      omega
    calc
      ((partGraph n 1).listChromaticNumber + (partGraph n 1)ᶜ.listChromaticNumber) *
          ((partGraph n 1).listChromaticNumber + (partGraph n 1)ᶜ.listChromaticNumber)
          ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hsum hsum
      _ = 4 * n * n := by ring
      _ ≤ 4 * n * (4 * b) := Nat.mul_le_mul_left (4 * n) hn_le_4b
      _ ≤ 36 * n * b := by nlinarith

theorem alon : type_of% @Erdos753.erdos_753.variants.alon := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  refine ⟨6 / Real.sqrt (Real.log 2), by positivity, ?_⟩
  intro n hn
  obtain ⟨G, hG⟩ := exists_graph_sq_bound n hn
  refine ⟨G, ?_⟩
  set b := Nat.log 2 n
  have hb_pow : (2 : ℝ) ^ b ≤ (n : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    push_cast at h
    exact h
  have hb_log : (b : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ b) hb_pow
    simpa [Real.log_pow] using h
  have hb_div : (b : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hb_log
  have hlogn_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set S : ℝ := (G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ)
  set R : ℝ := (6 / Real.sqrt (Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)
  have hS_nonneg : 0 ≤ S := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hS_sq : S * S ≤ R * R := by
    have hnat : S * S ≤ 36 * (n : ℝ) * (b : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hG
      push_cast at h
      exact h
    have hR_sq : R * R = 36 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
      dsimp only [R]
      have h1 : (Real.sqrt (Real.log 2)) ^ 2 = Real.log 2 :=
        Real.sq_sqrt (le_of_lt hlog2_pos)
      have h2 : (((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) *
          (((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) = (n : ℝ) * Real.log (n : ℝ) := by
        rw [← Real.rpow_add' (by positivity) (by norm_num)]
        norm_num
      calc
        ((6 / Real.sqrt (Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) *
            ((6 / Real.sqrt (Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))
            = (36 / (Real.sqrt (Real.log 2)) ^ 2) *
                ((((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2)) *
                 (((n : ℝ) * Real.log (n : ℝ)) ^ ((1 : ℝ) / 2))) := by ring
        _ = (36 / Real.log 2) * ((n : ℝ) * Real.log (n : ℝ)) := by rw [h1, h2]
        _ = 36 * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by ring
    rw [hR_sq]
    exact le_trans hnat (mul_le_mul_of_nonneg_left hb_div (by positivity))
  nlinarith

private lemma sq_le_two_pow (s : ℕ) (hs : 4 ≤ s) : s * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    rw [pow_succ]
    nlinarith

theorem result : type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc_pos, h_all⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * c))
  have h2c_pos : (0 : ℝ) < 2 * c := by positivity
  have h1_le_2cM : (1 : ℝ) ≤ 2 * c * (M : ℝ) := by
    have hlt : 1 < 2 * c * (M : ℝ) := by
      have := (div_lt_iff₀ h2c_pos).mp hM
      linarith
    linarith
  have hM_pos : 1 ≤ M := by
    by_contra h
    have hM0 : M = 0 := by omega
    subst hM0
    norm_num at h1_le_2cM
  set s := max 4 (72 * M)
  have hs4 : 4 ≤ s := le_max_left _ _
  have hsM : 72 * M ≤ s := le_max_right _ _
  set t := M * s
  have ht1 : 1 ≤ t := by
    dsimp only [t]
    nlinarith
  set n := 2 ^ (2 * t)
  have hn2 : 2 ≤ n := by
    dsimp only [n]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨G, hG⟩ := exists_graph_sq_bound n hn2
  have hspec := h_all n (by omega) G
  have hlog : Nat.log 2 n = 2 * t := Nat.log_pow (by norm_num) (2 * t)
  rw [hlog] at hG
  have hlin : 36 * (2 * t) ≤ 2 ^ s := by
    have h1 : 36 * (2 * t) = (72 * M) * s := by dsimp only [t]; ring
    have h2 : (72 * M) * s ≤ s * s := Nat.mul_le_mul_right s hsM
    exact le_trans (h1.le.trans h2) (sq_le_two_pow s hs4)
  have hsum_sq_le : ((G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ)) *
      ((G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ)) ≤
      ((n : ℝ) ^ ((1 : ℝ) / 2 + c)) * ((n : ℝ) ^ ((1 : ℝ) / 2 + c)) := by
    have hG_real : ((G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ)) *
        ((G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ)) ≤
        (n : ℝ) * (36 * (2 * (t : ℝ))) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hG
      push_cast at h
      linarith
    have hlin_real : 36 * (2 * (t : ℝ)) ≤ (2 : ℝ) ^ (4 * c * (t : ℝ)) := by
      have h1 : 36 * (2 * (t : ℝ)) ≤ (2 : ℝ) ^ s := by
        have h := (Nat.cast_le (α := ℝ)).mpr hlin
        push_cast at h
        exact h
      have h2 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (4 * c * (t : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) s]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have ht_eq : (t : ℝ) = (M : ℝ) * (s : ℝ) := by dsimp only [t]; push_cast; rfl
        rw [ht_eq]
        nlinarith
      exact le_trans h1 h2
    have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 2 + c)) * ((n : ℝ) ^ ((1 : ℝ) / 2 + c)) =
        (n : ℝ) * (2 : ℝ) ^ (4 * c * (t : ℝ)) := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ (2 * t : ℕ) := by dsimp only [n]; push_cast; rfl
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ))]
      have hexp : ((1 : ℝ) / 2 + c) + ((1 : ℝ) / 2 + c) = 1 + 2 * c := by ring
      rw [hexp, Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ)), Real.rpow_one]
      congr 1
      rw [hn_eq, ← Real.rpow_natCast (2 : ℝ) (2 * t), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hrpow_sq]
    exact le_trans hG_real (mul_le_mul_of_nonneg_left hlin_real (Nat.cast_nonneg n))
  have hS_nonneg : (0 : ℝ) ≤ (G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ) := by
    positivity
  have hR_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + c) := by positivity
  nlinarith

end Submission
