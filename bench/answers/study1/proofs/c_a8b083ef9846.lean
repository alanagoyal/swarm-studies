import FormalConjectures.ErdosProblems.«1090»
set_option linter.style.moduleDocstring false
open Polynomial

namespace Sub1090

lemma nat_aux {n x y x' y' : ℕ} (hx : x < n) (hx' : x' < n)
    (h : x + n * y = x' + n * y') : x = x' ∧ y = y' := by
  have h1 := congrArg (· % n) h
  have h2 := congrArg (· / n) h
  have hn : 0 < n := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h1
  simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at h2
  exact ⟨h1, h2⟩

variable {ι : Type} [Fintype ι]

noncomputable def pa (e : ι → ℕ) (w : ι → ℝ) : ℝ[X] := ∑ i, C (w i) * X ^ (e i)
noncomputable def pb (n : ℕ) (e : ι → ℕ) (w : ι → ℝ) : ℝ[X] := ∑ i, C (w i) * X ^ (n * e i)

lemma eval_pa (e : ι → ℕ) (w : ι → ℝ) (x : ℝ) : (pa e w).eval x = ∑ i, w i * x ^ (e i) := by
  simp [pa, eval_finsetSum]

lemma eval_pb (n : ℕ) (e : ι → ℕ) (w : ι → ℝ) (x : ℝ) :
    (pb n e w).eval x = ∑ i, w i * x ^ (n * e i) := by
  simp [pb, eval_finsetSum]

lemma coeff1 (n : ℕ) (e : ι → ℕ) (he : ∀ i, e i < n) (hinj : Function.Injective e)
    (w d : ι → ℝ) (i0 j0 : ι) :
    (pa e w * pb n e d).coeff (e i0 + n * e j0) = w i0 * d j0 := by
  rw [pa, pb, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
  have : ∀ i j, C (w i) * X ^ (e i) * (C (d j) * X ^ (n * e j))
      = C (w i * d j) * X ^ (e i + n * e j) := by
    intro i j; rw [C_mul, pow_add]; ring
  simp_rw [this, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (hinj (nat_aux (he i0) (he i0) h).2).symm
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    exact hi (hinj (nat_aux (he i0) (he i) h).1).symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeff2 (n : ℕ) (e : ι → ℕ) (he : ∀ i, e i < n) (hinj : Function.Injective e)
    (w d : ι → ℝ) (i0 j0 : ι) :
    (pb n e w * pa e d).coeff (e i0 + n * e j0) = w j0 * d i0 := by
  rw [pa, pb, Finset.sum_mul_sum, Polynomial.finsetSum_coeff]
  have : ∀ i j, C (w i) * X ^ (n * e i) * (C (d j) * X ^ (e j))
      = C (w i * d j) * X ^ (e j + n * e i) := by
    intro i j; rw [C_mul, pow_add]; ring
  simp_rw [this, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j0, Finset.sum_eq_single i0]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (hinj (nat_aux (he i0) (he j) h).1).symm
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h
    exact hi (hinj (nat_aux (he i0) (he j) h).2).symm
  · intro h; exact absurd (Finset.mem_univ _) h

end Sub1090

open Sub1090 in
theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  classical
  obtain ⟨ι, hι, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  have k0 : 0 < k := by omega
  let z0 : Fin k := ⟨0, k0⟩
  let n := Fintype.card ι
  let e : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have he : ∀ i, e i < n := fun i => (Fintype.equivFin ι i).isLt
  have hinj : Function.Injective e := fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  let cv : (ι → Fin k) → (ι → ℝ) := fun x i => ((x i : ℕ) : ℝ)
  let dv : (ι → Option (Fin k)) → ι → ℝ := fun g i => if g i = none then 1 else 0
  let wv : (ι → Fin k) × (ι → Option (Fin k)) → ι → ℝ := fun t i =>
    cv t.1 i - ((((t.2 i).getD z0 : Fin k) : ℕ) : ℝ)
  let P : (ι → Fin k) × (ι → Option (Fin k)) → ℝ[X] := fun t =>
    pa e (wv t) * pb n e (dv t.2) - pb n e (wv t) * pa e (dv t.2)
  let R : Finset ℝ := Finset.univ.biUnion (fun t => (P t).roots.toFinset)
  obtain ⟨M, hM⟩ := Finset.exists_le R
  let X : ℝ := max M 0 + 1
  have hXpos : 0 < X := by
    have := le_max_right M 0
    show 0 < max M 0 + 1
    linarith
  have hXR : X ∉ R := fun h => by
    have := hM X h
    have := le_max_left M 0
    change max M 0 + 1 ≤ M at *
    linarith
  let F : (ι → ℝ) → (Fin 2 → ℝ) := fun x => ![∑ i, x i * X ^ (e i), ∑ i, x i * X ^ (n * e i)]
  refine ⟨Finset.univ.image (fun x => F (cv x)), ?_⟩
  intro Col
  let C' : (ι → Fin k) → Fin 2 := fun x =>
    Col ⟨F (cv x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  obtain ⟨l, c, hc⟩ := H C'
  have hl : ∀ s i, (l s) i = (l.idxFun i).getD s := fun _ _ => rfl
  let v := F (dv l.idxFun)
  let p0 := F (cv (l z0))
  have hpt : ∀ s : Fin k, ∀ i, cv (l s) i = ((s : ℕ) : ℝ) * dv l.idxFun i + cv (l z0) i := by
    intro s i
    simp only [cv, dv, hl]
    cases h : l.idxFun i with
    | none => simp [z0]
    | some b => simp
  have hline : ∀ s : Fin k, F (cv (l s)) = ((s : ℕ) : ℝ) • v + p0 := by
    intro s
    funext j
    fin_cases j
    · show ∑ i, cv (l s) i * X ^ (e i)
          = ((s : ℕ) : ℝ) * (∑ i, dv l.idxFun i * X ^ (e i)) + ∑ i, cv (l z0) i * X ^ (e i)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpt s i]; ring
    · show ∑ i, cv (l s) i * X ^ (n * e i)
          = ((s : ℕ) : ℝ) * (∑ i, dv l.idxFun i * X ^ (n * e i))
            + ∑ i, cv (l z0) i * X ^ (n * e i)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hpt s i]; ring
  have hv : v ≠ 0 := by
    intro h0
    have h1 : v 0 = 0 := by rw [h0]; rfl
    have h2 : 0 < v 0 := by
      show 0 < ∑ i, dv l.idxFun i * X ^ (e i)
      obtain ⟨j0, hj0⟩ := l.proper
      apply Finset.sum_pos'
      · intro i _
        apply mul_nonneg
        · simp only [dv]; split_ifs <;> norm_num
        · exact pow_nonneg hXpos.le _
      · refine ⟨j0, Finset.mem_univ _, ?_⟩
        simp only [dv, hj0, if_true, one_mul]
        exact pow_pos hXpos _
    linarith
  refine ⟨Finset.univ.image (fun s => F (cv (l s))), ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · have hp0 : p0 ∈ (↑(Finset.univ.image (fun s => F (cv (l s)))) : Set (Fin 2 → ℝ)) := by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨z0, rfl⟩
    rw [collinear_iff_of_mem hp0]
    refine ⟨v, fun p hp => ?_⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨s, rfl⟩ := hp
    exact ⟨((s : ℕ) : ℝ), by rw [hline, vadd_eq_add]⟩
  · rw [ge_iff_le, Finset.card_image_of_injective]
    · simp
    · intro s t h
      simp only at h
      rw [hline, hline] at h
      have h' := add_right_cancel h
      have h'' := smul_left_injective ℝ hv h'
      simp only [Nat.cast_inj] at h''
      exact Fin.ext h''
  · intro y hy hspan
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    have hle : affineSpan ℝ (↑(Finset.univ.image (fun s => F (cv (l s)))) : Set (Fin 2 → ℝ))
        ≤ AffineSubspace.mk' p0 (Submodule.span ℝ {v}) := by
      apply affineSpan_le.mpr
      intro p hp
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
      obtain ⟨s, rfl⟩ := hp
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hline, vsub_eq_sub, add_sub_cancel_right,
        Submodule.mem_span_singleton]
      exact ⟨_, rfl⟩
    have hmem := hle hspan
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    let t : (ι → Fin k) × (ι → Option (Fin k)) := (z, l.idxFun)
    have hw : ∀ i, wv t i = cv z i - cv (l z0) i := fun i => rfl
    have hFw : F (wv t) = F (cv z) - p0 := by
      funext j
      fin_cases j
      · simp [F, p0, hw, sub_mul, Finset.sum_sub_distrib]
      · simp [F, p0, hw, sub_mul, Finset.sum_sub_distrib]
    have hP : P t = 0 := by
      by_contra hne
      apply hXR
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_univ _, ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, IsRoot.def]
      have hev : (P t).eval X = F (wv t) 0 * v 1 - F (wv t) 1 * v 0 := by
        simp only [P, eval_sub, eval_mul, eval_pa, eval_pb]
        rfl
      rw [hev, hFw, ← ha]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have key : ∀ i0 j0, wv t i0 * dv l.idxFun j0 - wv t j0 * dv l.idxFun i0 = 0 := by
      intro i0 j0
      have := congrArg (fun p => p.coeff (e i0 + n * e j0)) hP
      simp only [P, coeff_sub, coeff1 n e he hinj, coeff2 n e he hinj, coeff_zero] at this
      exact this
    obtain ⟨j0, hj0⟩ := l.proper
    have hz : z = l (z j0) := by
      funext i
      apply Fin.ext
      have hk' := key i j0
      have hd0 : dv l.idxFun j0 = 1 := by simp [dv, hj0]
      rw [hd0, hw, hw] at hk'
      have hl0 : cv (l z0) j0 = 0 := by simp [cv, hj0, z0]
      rw [hl0] at hk'
      rw [hl]
      cases hgi : l.idxFun i with
      | none =>
        have hdi : dv l.idxFun i = 1 := by simp [dv, hgi]
        have hli : cv (l z0) i = 0 := by simp [cv, hgi, z0]
        rw [hdi, hli] at hk'
        simp only [cv] at hk'
        simp only [Option.getD_none]
        exact_mod_cast (by linarith : ((z i : ℕ) : ℝ) = ((z j0 : ℕ) : ℝ))
      | some b =>
        have hdi : dv l.idxFun i = 0 := by simp [dv, hgi]
        have hli : cv (l z0) i = ((b : ℕ) : ℝ) := by simp [cv, hgi]
        rw [hdi, hli] at hk'
        simp only [cv] at hk'
        simp only [Option.getD_some]
        exact_mod_cast (by linarith : ((z i : ℕ) : ℝ) = ((b : ℕ) : ℝ))
    rw [hz]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · refine ⟨c, fun x hx => ?_⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact hc s