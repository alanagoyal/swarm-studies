import FormalConjectures.ErdosProblems.«1090»
open Polynomial Finset

namespace Sub1090

noncomputable def R {ι : Type} [Fintype ι] (e : ι → ℕ) (N : ℕ) (w v : ι → ℝ) : ℝ[X] :=
  ∑ a, ∑ b, C (w a * v b - w b * v a) * X ^ (e a + N * e b)

lemma R_eval {ι : Type} [Fintype ι] (e : ι → ℕ) (N : ℕ) (w v : ι → ℝ) (x : ℝ) :
    (R e N w v).eval x =
      (∑ a, w a * x ^ e a) * (∑ b, v b * x ^ (N * e b)) -
      (∑ a, w a * x ^ (N * e a)) * (∑ b, v b * x ^ e b) := by
  simp only [R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [pow_add]; ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    rw [pow_add]; ring

lemma R_coeff {ι : Type} [Fintype ι] (e : ι → ℕ) (N : ℕ) (he : ∀ i, e i < N)
    (he' : Function.Injective e) (w v : ι → ℝ) (a b : ι) :
    (R e N w v).coeff (e a + N * e b) = w a * v b - w b * v a := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (he a)
  simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    rw [if_neg]
    intro h
    apply hb'
    have : N * e b = N * e b' := by omega
    exact he' (Nat.eq_of_mul_eq_mul_left hN this).symm
  · simp
  · intro a' _ ha'
    apply Finset.sum_eq_zero
    intro b' _
    rw [if_neg]
    intro h
    apply ha'
    have h1 := congrArg (· % N) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he a), Nat.mod_eq_of_lt (he a')] at h1
    exact he' h1.symm
  · simp

end Sub1090

open Sub1090

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  set N := Fintype.card ι
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have he : ∀ i, e i < N := fun i => (Fintype.equivFin ι i).isLt
  have he' : Function.Injective e := fun i j h => (Fintype.equivFin ι).injective (Fin.ext h)
  let toR : (ι → Fin k) → (ι → ℝ) := fun p i => ((p i : ℕ) : ℝ)
  let ind : Finset ι → (ι → ℝ) := fun s i => if i ∈ s then 1 else 0
  let bad : Finset ℝ := Finset.univ.biUnion (fun τ : (ι → Fin k) × (ι → Fin k) × Finset ι =>
     (R e N (toR τ.1 - toR τ.2.1) (ind τ.2.2)).roots.toFinset)
  obtain ⟨x, hxpos, hxbad⟩ := (Set.Ioi_infinite (0:ℝ)).exists_notMem_finset bad
  have hxpos' : (0:ℝ) < x := hxpos
  let φ : (ι → ℝ) → (Fin 2 → ℝ) := fun y => ![∑ i, y i * x ^ e i, ∑ i, y i * x ^ (N * e i)]
  have key : ∀ (p q : ι → Fin k) (s : Finset ι),
      (φ (toR p - toR q)) 0 * (φ (ind s)) 1 - (φ (toR p - toR q)) 1 * (φ (ind s)) 0 = 0 →
      ∀ a b, (toR p - toR q) a * ind s b - (toR p - toR q) b * ind s a = 0 := by
    intro p q s h a b
    have hR : R e N (toR p - toR q) (ind s) = 0 := by
      by_contra hR
      apply hxbad
      rw [Finset.mem_biUnion]
      refine ⟨(p, q, s), Finset.mem_univ _, ?_⟩
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def, R_eval]
      simpa [φ] using h
    rw [← R_coeff e N he he', hR, coeff_zero]
  have φsub : ∀ y z : ι → ℝ, φ (y - z) = φ y - φ z := by
    intro y z; funext j; fin_cases j <;>
      simp [φ, sub_mul, Finset.sum_sub_distrib]
  have φlin : ∀ (y : ι → ℝ) (t : ℝ) (v : ι → ℝ), φ (y + t • v) = φ y + t • φ v := by
    intro y t v; funext j; fin_cases j <;>
      simp [φ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  let A : Finset (Fin 2 → ℝ) := Finset.univ.image (fun p => φ (toR p))
  refine ⟨A, fun Col => ?_⟩
  let C' : (ι → Fin k) → Fin 2 := fun p => Col ⟨φ (toR p), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨l, c, hl⟩ := hHJ C'
  let t0 : Fin k := ⟨0, by omega⟩
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let v := ind s
  obtain ⟨i0, hi0⟩ := l.proper
  have hlt : ∀ t : Fin k, toR (l t) = toR (l t0) + ((t : ℕ) : ℝ) • v := by
    intro t; funext i
    simp only [toR, v, ind, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases h : l.idxFun i with _ | a
    · rw [Combinatorics.Line.apply_none l _ i h, Combinatorics.Line.apply_none l _ i h]
      simp [t0]
    · simp [Combinatorics.Line.apply_def, h]
  let P0 := φ (toR (l t0))
  let V := φ v
  have hφl : ∀ t : Fin k, φ (toR (l t)) = P0 + ((t : ℕ) : ℝ) • V := by
    intro t; rw [hlt t, φlin]
  have hV0 : 0 < V 0 := by
    simp only [V, φ, v, ind, Matrix.cons_val_zero]
    apply Finset.sum_pos'
    · intro i _; split_ifs <;> positivity
    · refine ⟨i0, Finset.mem_univ _, ?_⟩
      simp [s, hi0]; positivity
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image (fun t => φ (toR (l t)))
  have hSA : S ⊆ A := by
    intro y hy
    simp only [S, Finset.mem_image] at hy
    obtain ⟨t, _, rfl⟩ := hy
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨S, hSA, ?_, ?_, ?_, c, ?_⟩
  · rw [collinear_iff_of_mem (p₀ := P0)]
    · refine ⟨V, fun y hy => ?_⟩
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
      obtain ⟨t, rfl⟩ := hy
      exact ⟨((t : ℕ) : ℝ), by rw [hφl, vadd_eq_add, add_comm]⟩
    · simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨t0, rfl⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro t t' h
      simp only at h
      rw [hφl, hφl] at h
      have h0 := congrFun h 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at h0
      have := mul_right_cancel₀ (ne_of_gt hV0) h0
      exact Fin.ext (by exact_mod_cast this)
  · intro y hy hspan
    simp only [A, Finset.mem_image] at hy
    obtain ⟨p, _, rfl⟩ := hy
    have hle : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤ AffineSubspace.mk' P0 (ℝ ∙ V) := by
      rw [affineSpan_le]
      intro y hy
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
      obtain ⟨t, rfl⟩ := hy
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hφl, vsub_eq_sub, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hmem := hle hspan
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hdet := key p (l t0) s (by
      rw [φsub]
      show (φ (toR p) - P0) 0 * V 1 - (φ (toR p) - P0) 1 * V 0 = 0
      rw [← hr]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    have hw : ∀ a, (toR p - toR (l t0)) a = (toR p - toR (l t0)) i0 * v a := by
      intro a
      have := hdet a i0
      have hv0 : ind s i0 = 1 := by simp [ind, s, hi0]
      rw [hv0] at this
      simp only [v]
      linarith
    have hp : p = l (p i0) := by
      funext a
      have ha := hw a
      rcases h : l.idxFun a with _ | b
      · rw [Combinatorics.Line.apply_none l _ a h]
        have hva : v a = 1 := by simp [v, ind, s, h]
        rw [hva, mul_one] at ha
        simp only [Pi.sub_apply, toR, Combinatorics.Line.apply_none l _ a h,
          Combinatorics.Line.apply_none l _ i0 hi0, sub_left_inj] at ha
        exact Fin.ext (by exact_mod_cast ha)
      · have hva : v a = 0 := by simp [v, ind, s, h]
        rw [hva, mul_zero] at ha
        simp only [Pi.sub_apply, toR, sub_eq_zero] at ha
        have h1 : l t0 a = b := by simp [Combinatorics.Line.apply_def, h]
        have h2 : l (p i0) a = b := by simp [Combinatorics.Line.apply_def, h]
        rw [h2, ← h1]
        exact Fin.ext (by exact_mod_cast ha)
    simp only [S, Finset.mem_image]
    exact ⟨p i0, Finset.mem_univ _, by rw [← hp]⟩
  · intro y hy
    simp only [S, Finset.mem_image] at hy
    obtain ⟨t, _, rfl⟩ := hy
    exact hl t