import FormalConjectures.ErdosProblems.«1090»

open Finset

theorem digits_eq_aux (M : ℕ) (hM : 0 < M) : ∀ (N : ℕ) (a b : Fin N → ℕ), (∀ j, a j < M) → (∀ j, b j < M) →
    ∑ j, a j * M ^ (j : ℕ) = ∑ j, b j * M ^ (j : ℕ) → a = b := by
  intro N
  induction N with
  | zero => intro a b _ _ _; funext j; exact j.elim0
  | succ n ih =>
    intro a b ha hb h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hA : ∑ x : Fin n, a x.succ * (M ^ (x:ℕ) * M) = M * ∑ x : Fin n, a x.succ * M ^ (x:ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    have hB : ∑ x : Fin n, b x.succ * (M ^ (x:ℕ) * M) = M * ∑ x : Fin n, b x.succ * M ^ (x:ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    rw [hA, hB] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % M) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at this
      exact this
    have hrest : (fun x : Fin n => a x.succ) = (fun x => b x.succ) := by
      apply ih
      · intro j; exact ha _
      · intro j; exact hb _
      · rw [h0] at h
        have := Nat.add_left_cancel h
        exact Nat.eq_of_mul_eq_mul_left hM this
    funext j
    refine Fin.cases h0 (fun i => ?_) j
    exact congrFun hrest i

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  classical
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let M : ℕ := 2 * N * k + 1
  have hM : 0 < M := Nat.succ_pos _
  let W : (ι → Fin k) → ℕ := fun x => ∑ i, (x i : ℕ) * M ^ (e i : ℕ)
  let T : (ι → Fin k) → ℕ := fun x => ∑ i, (x i : ℕ)
  let P : (ι → Fin k) → (Fin 2 → ℝ) := fun x => ![(T x : ℝ), (W x : ℝ)]
  have hT : ∀ x, T x ≤ N * k := by
    intro x
    calc T x = ∑ i, (x i : ℕ) := rfl
      _ ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => (x i).isLt.le)
      _ = N * k := by simp [N]
  refine ⟨Finset.univ.image P, ?_⟩
  intro C
  obtain ⟨l, c, hl⟩ := hHJ (fun x => C ⟨P x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  obtain ⟨i0, hi0⟩ := l.proper
  let ind : ι → ℕ := fun i => if l.idxFun i = none then 1 else 0
  let b : ι → ℕ := fun i => (l.idxFun i).elim 0 (fun a => (a : ℕ))
  have hlb : ∀ (t : Fin k) i, ((l t i : Fin k) : ℕ) = b i + ind i * t := by
    intro t i
    rw [Combinatorics.Line.apply_def]
    cases h : l.idxFun i <;> simp [b, ind, h]
  let s := ∑ i, ind i
  have hs : 1 ≤ s := by
    have : ind i0 = 1 := by simp [ind, hi0]
    calc 1 = ind i0 := this.symm
      _ ≤ s := Finset.single_le_sum (f := ind) (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
  have hs0 : s ≠ 0 := Nat.one_le_iff_ne_zero.mp hs
  have hsN : s ≤ N := by
    calc s = ∑ i, ind i := rfl
      _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun i _ => by simp only [ind]; split_ifs <;> simp)
      _ = N := by simp [N]
  have hbk : ∀ i, b i ≤ k := by
    intro i
    cases h : l.idxFun i with
    | none => simp [b, h]
    | some a =>
      have := a.isLt.le
      simp only [b, h, Option.elim_some]
      exact this
  let B := ∑ i, b i
  have hB : B ≤ N * k := by
    calc B = ∑ i, b i := rfl
      _ ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => hbk i)
      _ = N * k := by simp [N]
  let Wb := ∑ i, b i * M ^ (e i : ℕ)
  let WS := ∑ i, ind i * M ^ (e i : ℕ)
  have hTl : ∀ t : Fin k, T (l t) = B + s * t := by
    intro t
    simp only [T, hlb, Finset.sum_add_distrib, Finset.sum_mul, B, s]
  have hWl : ∀ t : Fin k, W (l t) = Wb + t * WS := by
    intro t
    simp only [W, hlb, add_mul, Finset.sum_add_distrib, Wb, WS, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  let p0 : Fin 2 → ℝ := ![(B : ℝ), (Wb : ℝ)]
  let v : Fin 2 → ℝ := ![(s : ℝ), (WS : ℝ)]
  have hpl : ∀ t : Fin k, P (l t) = (t : ℝ) • v + p0 := by
    intro t
    funext j
    fin_cases j
    · simp [P, hTl, p0, v]; ring
    · simp [P, hWl, p0, v]; ring
  let S := Finset.univ.image (fun t : Fin k => P (l t))
  have hSA : S ⊆ Finset.univ.image P := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hk0 : 0 < k := by omega
  have hp0S : p0 ∈ S := by
    refine Finset.mem_image.mpr ⟨⟨0, hk0⟩, Finset.mem_univ _, ?_⟩
    rw [hpl]; simp
  have memS : ∀ p, p ∈ (S : Set (Fin 2 → ℝ)) → ∃ t : Fin k, P (l t) = p := by
    intro p hp
    have hp' : p ∈ Finset.univ.image (fun t : Fin k => P (l t)) := Finset.mem_coe.mp hp
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hp'
    exact ⟨t, ht⟩
  refine ⟨S, hSA, ?_, ?_, ?_, ⟨c, ?_⟩⟩
  · rw [collinear_iff_of_mem (p₀ := p0) (Finset.mem_coe.mpr hp0S)]
    refine ⟨v, fun p hp => ?_⟩
    obtain ⟨t, rfl⟩ := memS p hp
    exact ⟨t, by rw [hpl]; rfl⟩
  · have hinj : Function.Injective (fun t : Fin k => P (l t)) := by
      intro t t' h
      have h0 := congrFun h 0
      simp only [P, Matrix.cons_val_zero] at h0
      have h1 : T (l t) = T (l t') := by exact_mod_cast h0
      rw [hTl, hTl] at h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel h1))
    rw [Finset.card_image_of_injective _ hinj]; simp
  · intro y hy hyS
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    have hle : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤ AffineSubspace.mk' p0 (ℝ ∙ v) := by
      rw [affineSpan_le]
      intro p hp
      obtain ⟨t, rfl⟩ := memS p hp
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hpl, vsub_eq_sub, add_sub_cancel_right]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    have hq := hle hyS
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hq
    obtain ⟨r, hr⟩ := hq
    have e0 := congrFun hr 0
    have e1 := congrFun hr 1
    simp only [P, v, p0, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at e0 e1
    have key : ((T q : ℝ) * WS + s * Wb : ℝ) = s * W q + B * WS := by
      have : ((T q:ℝ) - B) * WS = s * ((W q:ℝ) - Wb) := by rw [← e0, ← e1]; ring
      linarith
    have keyN : T q * WS + s * Wb = s * W q + B * WS := by exact_mod_cast key
    let f : ι → ℕ := fun i => T q * ind i + s * b i
    let g : ι → ℕ := fun i => s * q i + B * ind i
    have hf : ∑ i, f i * M ^ (e i : ℕ) = T q * WS + s * Wb := by
      simp only [f, WS, Wb, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    have hg : ∑ i, g i * M ^ (e i : ℕ) = s * W q + B * WS := by
      simp only [g, W, WS, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    have hre : ∀ h : ι → ℕ, ∑ i, h i * M ^ (e i : ℕ) = ∑ j : Fin N, h (e.symm j) * M ^ (j : ℕ) := by
      intro h
      rw [← Equiv.sum_comp e.symm]
      apply Finset.sum_congr rfl; intro j _; simp
    have h2 : 2 * N * k = N * k + N * k := by ring
    have hfb : ∀ i, f i < M := by
      intro i
      have h1 : T q * ind i ≤ N * k := by
        simp only [ind]; split_ifs
        · simpa using hT q
        · simp
      have h3 : s * b i ≤ N * k := Nat.mul_le_mul hsN (hbk i)
      simp only [f, M]; omega
    have hgb : ∀ i, g i < M := by
      intro i
      have h1 : B * ind i ≤ N * k := by
        simp only [ind]; split_ifs
        · simpa using hB
        · simp
      have h3 : s * (q i : ℕ) ≤ N * k := Nat.mul_le_mul hsN (q i).isLt.le
      simp only [g, M]; omega
    have hfg : (fun j => f (e.symm j)) = (fun j => g (e.symm j)) := by
      apply digits_eq_aux M hM N
      · intro j; exact hfb _
      · intro j; exact hgb _
      · rw [← hre f, ← hre g, hf, hg, keyN]
    have hfg' : ∀ i, f i = g i := by
      intro i
      have := congrFun hfg (e i)
      simpa using this
    have hnone : ∀ i, l.idxFun i = none → T q = s * q i + B := by
      intro i hi
      have := hfg' i
      simp only [f, g, ind, b, hi] at this
      simpa using this
    have hsome : ∀ i a, l.idxFun i = some a → (q i : ℕ) = a := by
      intro i a hi
      have := hfg' i
      simp only [f, g, ind, b, hi] at this
      simp at this
      exact (this.resolve_right hs0).symm
    have hqeq : q = l (q i0) := by
      funext i
      apply Fin.ext
      rw [hlb]
      cases h : l.idxFun i with
      | none =>
        have a1 := hnone i h
        have a2 := hnone i0 hi0
        have : s * (q i : ℕ) = s * q i0 := by omega
        simp [b, ind, h]
        exact Nat.eq_of_mul_eq_mul_left hs this
      | some a =>
        simp [b, ind, h]
        exact hsome i a h
    rw [hqeq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hl t
