import FormalConjectures.ErdosProblems.«1090»

open Polynomial in
lemma key_inj {ι : Type*} (e : ι → ℕ) (he : Function.Injective e) (N : ℕ) (hN : ∀ i, e i < N)
    {i j i' j' : ι} (h : e i + N * e j = e i' + N * e j') : i = i' ∧ j = j' := by
  have hpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hN i)
  have h1 : e i = e i' := by
    have := congrArg (· % N) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hN _)] using this
  have h2 : e j = e j' := by
    have := congrArg (· / N) h
    simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hN _)] at this
    simpa using this
  exact ⟨he h1, he h2⟩

open Polynomial in
lemma generic {ι T : Type*} [Fintype ι] [Fintype T] (e : ι → ℕ) (he : Function.Injective e)
    (N : ℕ) (hN : ∀ i, e i < N) (W V : T → ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ τ, (∃ i j, W τ i * V τ j ≠ W τ j * V τ i) →
      (∑ i, W τ i * t ^ e i) * (∑ j, V τ j * t ^ (N * e j))
        - (∑ i, W τ i * t ^ (N * e i)) * (∑ j, V τ j * t ^ e j) ≠ 0 := by
  classical
  let P : T → ℝ[X] := fun τ =>
    ∑ i, ∑ j, C (W τ i * V τ j - W τ j * V τ i) * X ^ (e i + N * e j)
  have hev : ∀ τ (t : ℝ), (P τ).eval t =
      (∑ i, W τ i * t ^ e i) * (∑ j, V τ j * t ^ (N * e j))
        - (∑ i, W τ i * t ^ (N * e i)) * (∑ j, V τ j * t ^ e j) := by
    intro τ t
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
      Finset.sum_comm (f := fun i j => W τ i * t ^ (N * e i) * (V τ j * t ^ e j))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [pow_add, pow_mul]; ring
  have hcoeff : ∀ τ i0 j0, (P τ).coeff (e i0 + N * e j0) = W τ i0 * V τ j0 - W τ j0 * V τ i0 := by
    intro τ i0 j0
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (key_inj e he N hN h).2.symm
    · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro h
      exact hi (key_inj e he N hN h).1.symm
    · simp
  have hne : ∀ τ, (∃ i j, W τ i * V τ j ≠ W τ j * V τ i) → P τ ≠ 0 := by
    rintro τ ⟨i, j, hij⟩ h0
    have := hcoeff τ i j
    rw [h0, Polynomial.coeff_zero] at this
    exact hij (sub_eq_zero.mp this.symm)
  let Q : ℝ[X] := ∏ τ ∈ Finset.univ.filter (fun τ => ∃ i j, W τ i * V τ j ≠ W τ j * V τ i), P τ
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun τ hτ => hne τ (Finset.mem_filter.mp hτ).2)
  obtain ⟨t, ht, hroot⟩ :=
    ((Set.Ioi_infinite (0:ℝ)).diff (Polynomial.finite_setOf_isRoot hQ)).nonempty
  refine ⟨t, ht, fun τ hτ => ?_⟩
  rw [← hev]
  intro h0
  apply hroot
  simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩) h0

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  classical
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have he : Function.Injective e := fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  have hN : ∀ i, e i < Fintype.card ι := fun i => (Fintype.equivFin ι i).isLt
  let xv : (ι → Option (Fin k)) → ι → ℝ := fun f i => (f i).elim 0 (fun b => ((b : ℕ) : ℝ))
  let vv : (ι → Option (Fin k)) → ι → ℝ := fun f i => (f i).elim 1 (fun _ => 0)
  let emb : (ι → Fin k) → ι → ℝ := fun q i => ((q i : ℕ) : ℝ)
  obtain ⟨t, ht, hgen⟩ := generic (T := (ι → Fin k) × (ι → Option (Fin k))) e he
    (Fintype.card ι) hN (fun p => emb p.1 - xv p.2) (fun p => vv p.2)
  set N := Fintype.card ι
  let p0 : (ι → ℝ) → ℝ := fun y => ∑ i, y i * t ^ e i
  let p1 : (ι → ℝ) → ℝ := fun y => ∑ i, y i * t ^ (N * e i)
  let π : (ι → ℝ) → (Fin 2 → ℝ) := fun y => ![p0 y, p1 y]
  have hp0 : ∀ x v : ι → ℝ, ∀ s : ℝ, p0 (x + s • v) = p0 x + s * p0 v := by
    intro x v s
    simp only [p0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hp1 : ∀ x v : ι → ℝ, ∀ s : ℝ, p1 (x + s • v) = p1 x + s * p1 v := by
    intro x v s
    simp only [p1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  let A : Finset (Fin 2 → ℝ) := Finset.univ.image (fun q => π (emb q))
  refine ⟨A, fun C => ?_⟩
  have hmemA : ∀ q, π (emb q) ∈ A := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨l, c, hc⟩ := hHJ (fun q => C ⟨π (emb q), hmemA q⟩)
  obtain ⟨j0, hj0⟩ := l.proper
  set f := l.idxFun with hf
  have hj0' : f j0 = none := hj0
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image (fun a : Fin k => π (emb (l a)))
  have hSA : S ⊆ A := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmemA _
  have hembl : ∀ a : Fin k, emb (l a) = xv f + ((a:ℕ):ℝ) • vv f := by
    intro a
    funext i
    simp only [emb, xv, vv, hf, Combinatorics.Line.apply_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    cases l.idxFun i <;> simp
  have hlin : ∀ a : Fin k, π (emb (l a)) = π (xv f) + ((a : ℕ) : ℝ) • π (vv f) := by
    intro a
    rw [hembl a]
    funext m
    fin_cases m
    · simp [π, hp0]
    · simp [π, hp1]
  have hD : 0 < p0 (vv f) := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg ?_ (pow_pos ht _).le)
      ⟨j0, Finset.mem_univ _, by simp [vv, hj0', pow_pos ht]⟩
    simp only [vv]
    cases f i <;> simp
  have hinj : Function.Injective (fun a : Fin k => π (emb (l a))) := by
    intro a b hab
    simp only at hab
    rw [hlin, hlin] at hab
    have h0 := congrFun hab 0
    simp only [π, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    have : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
      have h0' : ((a : ℕ) : ℝ) * p0 (vv f) = ((b : ℕ) : ℝ) * p0 (vv f) := by linarith
      exact mul_right_cancel₀ hD.ne' h0'
    exact Fin.ext (by exact_mod_cast this)
  have hk0 : 0 < k := by omega
  have hbase : π (xv f) ∈ S := by
    refine Finset.mem_image.mpr ⟨⟨0, hk0⟩, Finset.mem_univ _, ?_⟩
    rw [hlin]; simp
  refine ⟨S, hSA, ?_, ?_, ?_, c, ?_⟩
  · rw [collinear_iff_of_mem (p₀ := π (xv f)) (by exact_mod_cast hbase)]
    refine ⟨π (vv f), fun p hp => ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (by exact_mod_cast hp : p ∈ S)
    exact ⟨((a : ℕ) : ℝ), by rw [hlin, vadd_eq_add, add_comm]⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro y hyA hyS
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hyA
    have hle : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' (π (xv f)) (ℝ ∙ π (vv f)) := by
      rw [affineSpan_le]
      intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (by exact_mod_cast hp : p ∈ S)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hlin, vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hm := hle hyS
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hm
    obtain ⟨s, hs⟩ := hm
    have e0 := congrFun hs 0
    have e1 := congrFun hs 1
    simp only [π, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    have hW0 : ∑ i, (emb q - xv f) i * t ^ e i = p0 (emb q) - p0 (xv f) := by
      simp only [p0, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hW1 : ∑ i, (emb q - xv f) i * t ^ (N * e i) = p1 (emb q) - p1 (xv f) := by
      simp only [p1, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hpar : ∀ i j, (emb q - xv f) i * vv f j = (emb q - xv f) j * vv f i := by
      by_contra hcon
      push_neg at hcon
      apply hgen (q, f) hcon
      simp only
      rw [hW0, hW1]
      change (p0 (emb q) - p0 (xv f)) * p1 (vv f) - (p1 (emb q) - p1 (xv f)) * p0 (vv f) = 0
      rw [← e0, ← e1]; ring
    have hq : q = l (q j0) := by
      rw [Combinatorics.Line.apply_def]
      funext i
      show q i = (f i).getD (q j0)
      have h := hpar i j0
      simp only [Pi.sub_apply, emb, xv, vv] at h
      cases hfi : f i with
      | none =>
        simp only [Option.getD_none]
        simp [hfi, hj0'] at h
        first
          | exact h
          | exact Fin.ext (by exact_mod_cast h)
          | exact Fin.ext (by exact_mod_cast h.symm)
      | some b =>
        simp only [Option.getD_some]
        simp [hfi, hj0'] at h
        first
          | exact h
          | exact Fin.ext (by exact_mod_cast h)
          | exact Fin.ext (by exact_mod_cast (sub_eq_zero.mp h))
    rw [hq]
    exact Finset.mem_image.mpr ⟨q j0, Finset.mem_univ _, rfl⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hc a