import FormalConjectures.ErdosProblems.«753»
/-! Finite counts of assignments reserving colours for parts. -/
open Finset SimpleGraph
namespace ListReserve

theorem reserve {V P : Type*} [Fintype V] [Nonempty V] [Fintype P]
    {r k : ℕ} (hr : 0 < r) (part : V → Fin r) (L : V → Finset P)
    (hL : ∀ v, (L v).card = k)
    (h : Fintype.card V * (r-1)^k < r^k) :
    ∃ f : P → Fin r, ∀ v, ∃ a ∈ L v, f a = part v := by
  classical
  let bad (v : V) : Finset (P → Fin r) := Fintype.piFinset fun a : P =>
    if a ∈ L v then univ.erase (part v) else univ
  have count (v : V) : (bad v).card = (r-1)^k * r^(Fintype.card P - k) := by
    change (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    rw [Finset.prod_ite]
    have heq : univ.filter (fun a => a ∈ L v) = L v := by ext x; simp
    have hneq : univ.filter (fun a => a ∉ L v) = (L v)ᶜ := by ext x; simp
    simp [heq, hneq, hL, Finset.card_compl]
  have hle : k ≤ Fintype.card P := by
    rw [← hL (Classical.arbitrary V)]
    exact card_le_univ _
  have hbad : (univ.biUnion bad).card < (univ : Finset (P → Fin r)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    simp only [count, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.mul_assoc]
    calc
      _ < r^k * r^(Fintype.card P - k) := Nat.mul_lt_mul_of_pos_right h (pow_pos hr _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  obtain ⟨f, hf⟩ : ∃ f : P → Fin r, f ∉ univ.biUnion bad := by
    by_contra! hall
    exact (not_le_of_gt hbad) (card_le_card (fun a _ => hall a))
  refine ⟨f, fun v => ?_⟩
  by_contra! hm
  apply hf
  apply mem_biUnion.mpr
  refine ⟨v, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro a
  by_cases ha : a ∈ L v
  · simp [ha, hm a ha]
  · simp [ha]

theorem list_bound {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {r k : ℕ} (hr : 0 < r) (part : V → Fin r)
    (hp : ∀ ⦃v w⦄, G.Adj v w → part v ≠ part w)
    (h : Fintype.card V * (r-1)^k < r^k) : G.listChromaticNumber ≤ k := by
  classical
  apply Nat.sInf_le
  change G.IsKChoosable k
  intro L hL
  let U := univ.biUnion L
  have hU (v : V) : L v ⊆ U := fun a ha => mem_biUnion.mpr ⟨v, mem_univ _, ha⟩
  let M (v : V) := (L v).subtype (fun a => a ∈ U)
  have hM (v : V) : (M v).card = k := by
    dsimp [M]
    rw [card_subtype, filter_eq_self.mpr (hU v), hL v]
  obtain ⟨f, hf⟩ := reserve hr part M hM h
  choose a ha he using hf
  refine ⟨Coloring.mk (fun v => (a v).val) ?_, ?_⟩
  · intro v w hvw heq
    apply hp hvw
    rw [← he v, ← he w]
    exact congrArg f (Subtype.ext heq)
  · intro v
    change (a v).val ∈ L v
    simpa [M] using ha v

theorem half_count (r : ℕ) (hr : 0 < r) : 2 * (r-1)^r ≤ r^r := by
  have expand (a b : ℕ) : a^b*(a+b) ≤ (a+1)^b*a := by
    induction b with
    | zero => simp
    | succ b ih =>
      calc
        a^(b+1)*(a+(b+1)) ≤ a^b*(a+b)*(a+1) := by
          rw [pow_succ]
          nlinarith [Nat.zero_le (a^b*b)]
        _ ≤ (a+1)^(b+1)*a := by
          rw [pow_succ]
          nlinarith [Nat.mul_le_mul_right (a+1) ih]
  obtain _ | a := r
  · omega
  cases a with
  | zero => decide
  | succ a =>
    simp only [Nat.succ_sub_one]
    have h := expand (a+1) (a+1+1)
    apply Nat.le_of_mul_le_mul_right (c := a+1) ?_ (by omega)
    nlinarith [Nat.zero_le ((a+1)^(a+1+1))]

theorem sufficient_dyadic (m : ℕ) :
    let r := 2^m
    r*r*(r-1)^(r*(2*m+1)) < r^(r*(2*m+1)) := by
  dsimp only
  let r := 2^m
  change r*r*(r-1)^(r*(2*m+1)) < r^(r*(2*m+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have h := Nat.pow_le_pow_left (half_count r hr) (2*m+1)
  rw [mul_pow] at h
  rw [pow_mul, pow_mul]
  by_cases he : r = 1
  · simp [he]
  have hpos : 0 < ((r-1)^r)^(2*m+1) := by
    have : 0 < r-1 := by omega
    positivity
  apply lt_of_lt_of_le _ h
  apply Nat.mul_lt_mul_of_pos_right _ hpos
  change 2^m * 2^m < 2^(2*m+1)
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  omega

theorem square_graph (r : ℕ) :
    ∃ (G : SimpleGraph (Fin (r*r))) (x y : Fin (r*r) → Fin r),
      (∀ ⦃i j⦄, G.Adj i j → x i ≠ x j) ∧
      (∀ ⦃i j⦄, Gᶜ.Adj i j → y i ≠ y j) := by
  let e : Fin (r*r) ≃ Fin r × Fin r := finProdFinEquiv.symm
  let G : SimpleGraph (Fin (r*r)) :=
    { Adj := fun i j => (e i).1 ≠ (e j).1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨G, fun i => (e i).1, fun i => (e i).2, ?_, ?_⟩
  · intro i j hij
    exact hij
  · intro i j h h₂
    obtain ⟨hne, hadj⟩ := (G.compl_adj i j).mp h
    apply hne
    apply e.injective
    exact Prod.ext (Classical.byContradiction hadj) h₂

theorem growth {c : ℝ} (hc : 0 < c) : ∃ m : ℕ,
    2*((2:ℝ)^m*(2*(m:ℝ)+1)) ≤
      ((2:ℝ)^m*(2:ℝ)^m)^((1:ℝ)/2+c) := by
  let q : ℝ := (4:ℝ)^c
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hc
  have hlim : Filter.Tendsto (fun m : ℕ => (m:ℝ)/q^m)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hq)
  obtain ⟨m, h₁, h₂⟩ := ((hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/8)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h₂
  have hpos : 0 < q^m := pow_pos (lt_trans zero_lt_one hq) _
  change (m:ℝ)/q^m < 1/8 at h₁
  have hsize : 2*(2*(m:ℝ)+1) ≤ q^m := by
    have := (div_lt_iff₀ hpos).mp h₁
    linarith
  have hpow (a : ℝ) : ((4:ℝ)^m)^a = ((4:ℝ)^a)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),
      mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4), Real.rpow_natCast]
  have hroot : (4:ℝ)^((1:ℝ)/2) = 2 := by
    rw [← Real.sqrt_eq_rpow]; norm_num
  refine ⟨m, ?_⟩
  rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num, hpow,
    Real.rpow_add (by norm_num : (0:ℝ)<4), hroot, mul_pow]
  change _ ≤ (2:ℝ)^m*q^m
  nlinarith [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ (2:ℝ)^m)]

end ListReserve

theorem Submission.result : type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨m, hm⟩ := ListReserve.growth hc
  let r := 2^m
  let k := r*(2*m+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hn : 0 < r*r := Nat.mul_pos hr hr
  letI : Nonempty (Fin (r*r)) := ⟨⟨0, hn⟩⟩
  obtain ⟨G, x, y, hx, hy⟩ := ListReserve.square_graph r
  have H : Fintype.card (Fin (r*r)) * (r-1)^k < r^k := by
    simpa only [Fintype.card_fin, k, r] using ListReserve.sufficient_dyadic m
  have hG := ListReserve.list_bound G hr x hx H
  have hGc := ListReserve.list_bound Gᶜ hr y hy H
  have hs : (G.listChromaticNumber:ℝ) + (Gᶜ.listChromaticNumber:ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show G.listChromaticNumber + Gᶜ.listChromaticNumber ≤ 2*k by omega)
  have hu : 2*(k:ℝ) ≤ (↑(r*r):ℝ)^((1:ℝ)/2+c) := by
    simpa [k, r, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hm
  exact (not_lt_of_ge (hs.trans hu)) (hall (r*r) hn G)
