import FormalConjectures.ErdosProblems.«1090»
import Mathlib.Combinatorics.HalesJewett

/-!
# Proof of Erdős Problem 1090

For every `k ≥ 3`, we prove that there exists a finite set `A ⊂ ℝ²` such that in any
2-coloring of `A`, some line contains at least `k` points of `A` and all points of `A`
on that line have the same color.

We embed the Hales–Jewett hypercube `(ι → Fin k)` into `(ι → ℝ)` and apply a linear
projection `π_t(x) = (∑ i, t^(e i) x_i, ∑ i, t^(d * e i) x_i)` for a real parameter `t`
avoiding the roots of finitely many nonzero univariate polynomials.
-/

namespace Erdos1090Proof

open Polynomial

private lemma pair_enc_inj {d : ℕ} {a b a' b' : Fin d}
    (h : (a : ℕ) + d * (b : ℕ) = (a' : ℕ) + d * (b' : ℕ)) :
    a = a' ∧ b = b' := by
  have ha : (a : ℕ) < d := a.isLt
  have ha' : (a' : ℕ) < d := a'.isLt
  have hb : (b : ℕ) = (b' : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : d * ((b : ℕ) + 1) ≤ d * (b' : ℕ) := Nat.mul_le_mul_left d hlt
      have hmul' : d * (b : ℕ) + d ≤ d * (b' : ℕ) := by simpa [Nat.mul_add] using hmul
      omega
    · have hmul : d * ((b' : ℕ) + 1) ≤ d * (b : ℕ) := Nat.mul_le_mul_left d hgt
      have hmul' : d * (b' : ℕ) + d ≤ d * (b : ℕ) := by simpa [Nat.mul_add] using hmul
      omega
  have ha_eq : (a : ℕ) = (a' : ℕ) := by
    rw [hb] at h
    omega
  exact ⟨Fin.ext ha_eq, Fin.ext hb⟩

private noncomputable def injPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (u v : ι → ℝ) : Polynomial ℝ :=
  ∑ i : ι, C (u i - v i) * X ^ (e i : ℕ)

private lemma coeff_injPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (u v : ι → ℝ) (i₀ : ι) :
    (injPoly e u v).coeff (e i₀ : ℕ) = u i₀ - v i₀ := by
  classical
  unfold injPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    have hne : (e i₀ : ℕ) ≠ (e i : ℕ) := fun h =>
      hi (e.injective (Fin.ext h.symm))
    rw [if_neg hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private noncomputable def detPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (x y : ι → ℝ) : Polynomial ℝ :=
  ∑ i : ι, ∑ j : ι,
    C (x i * y j - x j * y i) * X ^ ((e i : ℕ) + Fintype.card ι * (e j : ℕ))

private lemma coeff_detPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (x y : ι → ℝ) (i₀ j₀ : ι) :
    (detPoly e x y).coeff ((e i₀ : ℕ) + Fintype.card ι * (e j₀ : ℕ)) =
      x i₀ * y j₀ - x j₀ * y i₀ := by
  classical
  unfold detPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : (e i₀ : ℕ) + Fintype.card ι * (e j₀ : ℕ) ≠
          (e i₀ : ℕ) + Fintype.card ι * (e j : ℕ) := fun h =>
        hj (e.injective (pair_enc_inj h.symm).2)
      rw [if_neg hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    have hne : (e i₀ : ℕ) + Fintype.card ι * (e j₀ : ℕ) ≠
        (e i : ℕ) + Fintype.card ι * (e j : ℕ) := fun h =>
      hi (e.injective (pair_enc_inj h.symm).1)
    rw [if_neg hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

private noncomputable def proj {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (x : ι → ℝ) : Fin 2 → ℝ :=
  fun m => if m = 0 then ∑ i : ι, t ^ (e i : ℕ) * x i
           else ∑ i : ι, t ^ (Fintype.card ι * (e i : ℕ)) * x i

private lemma proj_zero {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (x : ι → ℝ) :
    proj e t x 0 = ∑ i : ι, t ^ (e i : ℕ) * x i := by
  simp [proj]

private lemma proj_one {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (x : ι → ℝ) :
    proj e t x 1 = ∑ i : ι, t ^ (Fintype.card ι * (e i : ℕ)) * x i := by
  simp [proj]

private lemma proj_add {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (x y : ι → ℝ) :
    proj e t (x + y) = proj e t x + proj e t y := by
  ext m
  simp only [proj, Pi.add_apply]
  split_ifs <;> simp [mul_add, Finset.sum_add_distrib]

private lemma proj_sub {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (x y : ι → ℝ) :
    proj e t (x - y) = proj e t x - proj e t y := by
  ext m
  simp only [proj, Pi.sub_apply]
  split_ifs <;> simp [mul_sub, Finset.sum_sub_distrib]

private lemma proj_smul {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (t : ℝ) (r : ℝ) (x : ι → ℝ) :
    proj e t (r • x) = r • proj e t x := by
  ext m
  simp only [proj, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private lemma eval_injPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (u v : ι → ℝ) (t : ℝ) :
    (injPoly e u v).eval t = proj e t u 0 - proj e t v 0 := by
  simp only [injPoly, proj_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma eval_detPoly {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (x y : ι → ℝ) (t : ℝ) :
    (detPoly e x y).eval t =
      proj e t x 0 * proj e t y 1 - proj e t x 1 * proj e t y 0 := by
  simp only [detPoly, proj_zero, proj_one, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  have hswap :
      (∑ i : ι, ∑ j : ι, t ^ (Fintype.card ι * (e i : ℕ)) * x i * (t ^ (e j : ℕ) * y j)) =
      ∑ i : ι, ∑ j : ι, t ^ (Fintype.card ι * (e j : ℕ)) * x j * (t ^ (e i : ℕ) * y i) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add]
  ring

private lemma exists_eval_ne_zero_of_finset (polys : Finset (Polynomial ℝ))
    (hpolys : ∀ p ∈ polys, p ≠ 0) :
    ∃ t : ℝ, ∀ p ∈ polys, p.eval t ≠ 0 := by
  let P : Polynomial ℝ := ∏ p ∈ polys, p
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hpolys
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  refine ⟨t, fun p hp => ?_⟩
  have hPt : P.eval t ≠ 0 := by
    intro hev
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact hev
  have hprod : (∏ q ∈ polys, q.eval t) ≠ 0 := by
    rwa [← Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mp hprod p hp

end Erdos1090Proof

open Erdos1090Proof in
theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨ι, _, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let embed : (ι → Fin k) → (ι → ℝ) := fun f i => ((f i : ℕ) : ℝ)
  let B : Finset (ι → ℝ) := Finset.univ.image embed
  let P₁ : Finset (Polynomial ℝ) := (B ×ˢ B).image (fun p => injPoly e p.1 p.2)
  let P₂ : Finset (Polynomial ℝ) :=
    (B ×ˢ (B ×ˢ B)).image (fun p => detPoly e (p.2.1 - p.1) (p.2.2 - p.1))
  let polys : Finset (Polynomial ℝ) := (P₁ ∪ P₂).filter (· ≠ 0)
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_finset polys (fun p hp => (Finset.mem_filter.mp hp).2)
  let π : (ι → ℝ) → (Fin 2 → ℝ) := proj e t
  have hπ_inj : ∀ u ∈ B, ∀ v ∈ B, π u = π v → u = v := by
    intro u hu v hv huv
    have hev : (injPoly e u v).eval t = 0 := by
      rw [eval_injPoly]
      change π u 0 - π v 0 = 0
      rw [huv, sub_self]
    have hzero : injPoly e u v = 0 := by
      by_contra hne
      have hmem : injPoly e u v ∈ polys := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_union_left _ ?_, hne⟩
        exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
      exact ht _ hmem hev
    ext i
    have hcoeff : u i - v i = 0 := by
      rw [← coeff_injPoly e u v i, hzero, Polynomial.coeff_zero]
    linarith
  have hπ_det : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B,
      π (v - u) 0 * π (w - u) 1 - π (v - u) 1 * π (w - u) 0 = 0 →
      detPoly e (v - u) (w - u) = 0 := by
    intro u hu v hv w hw hdet
    have hev : (detPoly e (v - u) (w - u)).eval t = 0 := by
      rw [eval_detPoly]
      exact hdet
    by_contra hne
    have hmem : detPoly e (v - u) (w - u) ∈ polys := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_union_right _ ?_, hne⟩
      exact Finset.mem_image.mpr
        ⟨(u, (v, w)), Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩, rfl⟩
    exact ht _ hmem hev
  let A : Finset (Fin 2 → ℝ) := B.image π
  refine ⟨A, fun C => ?_⟩
  have hmemA : ∀ f : ι → Fin k, π (embed f) ∈ A := fun f =>
    Finset.mem_image_of_mem π (Finset.mem_image_of_mem embed (Finset.mem_univ f))
  let C₀ : (ι → Fin k) → Fin 2 := fun f => C ⟨π (embed f), hmemA f⟩
  obtain ⟨l, c, hc⟩ := hHJ C₀
  obtain ⟨i₀, hi₀⟩ := l.proper
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, by omega⟩
  let u : ι → ℝ := embed (l a0)
  let v : ι → ℝ := embed (l a1)
  have huB : u ∈ B := Finset.mem_image_of_mem embed (Finset.mem_univ _)
  have hvB : v ∈ B := Finset.mem_image_of_mem embed (Finset.mem_univ _)
  have hline : ∀ a : Fin k, embed (l a) = u + ((a : ℕ) : ℝ) • (v - u) := by
    intro a
    ext i
    simp only [u, v, embed, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    cases hidx : l.idxFun i with
    | none =>
      rw [l.apply_none a i hidx, l.apply_none a0 i hidx, l.apply_none a1 i hidx]
      simp [a0, a1]
    | some b =>
      rw [l.apply_some hidx, l.apply_some hidx, l.apply_some hidx]
      ring
  have hπline : ∀ a : Fin k, π (embed (l a)) = π u + ((a : ℕ) : ℝ) • (π v - π u) := by
    intro a
    simp only [π]
    rw [hline a, proj_add, proj_smul, proj_sub]
  let S : Finset (Fin 2 → ℝ) := Finset.univ.image (fun a : Fin k => π (embed (l a)))
  have hSA : S ⊆ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact hmemA (l a)
  refine ⟨S, hSA, ?_, ?_, ?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨π u, π v - π u, ?_⟩
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨a, _, rfl⟩
    refine ⟨((a : ℕ) : ℝ), ?_⟩
    rw [hπline a, vadd_eq_add, add_comm]
  · have hinj : Function.Injective (fun a : Fin k => π (embed (l a))) := by
      intro a b hab
      have h1 : embed (l a) = embed (l b) :=
        hπ_inj _ (Finset.mem_image_of_mem embed (Finset.mem_univ _))
          _ (Finset.mem_image_of_mem embed (Finset.mem_univ _)) hab
      have h2 : embed (l a) i₀ = embed (l b) i₀ := congrFun h1 i₀
      simp only [embed] at h2
      rw [l.apply_none a i₀ hi₀, l.apply_none b i₀ hi₀] at h2
      exact Fin.ext (Nat.cast_injective h2)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro y hyA hySpan
    let L_sub : AffineSubspace ℝ (Fin 2 → ℝ) :=
      AffineSubspace.mk' (π u) (Submodule.span ℝ {π v - π u})
    have hS_sub : (S : Set (Fin 2 → ℝ)) ⊆ (L_sub : Set (Fin 2 → ℝ)) := by
      intro p hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨a, _, rfl⟩
      show π (embed (l a)) ∈ L_sub
      rw [AffineSubspace.mem_mk', vsub_eq_sub, hπline a, add_sub_cancel_left]
      exact Submodule.mem_span_singleton.mpr ⟨((a : ℕ) : ℝ), rfl⟩
    have hle : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤ L_sub := affineSpan_le.mpr hS_sub
    have hyL : y ∈ L_sub := hle hySpan
    rcases Finset.mem_image.mp hyA with ⟨w, hwB, rfl⟩
    rcases Finset.mem_image.mp hwB with ⟨f, _, rfl⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hyL
    rcases Submodule.mem_span_singleton.mp hyL with ⟨r, hr⟩
    have hπwu : π (embed f - u) = r • π (v - u) := by
      simp only [π]
      rw [proj_sub, proj_sub]
      exact hr.symm
    have hdet : π (v - u) 0 * π (embed f - u) 1 - π (v - u) 1 * π (embed f - u) 0 = 0 := by
      rw [hπwu]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have hzero : detPoly e (v - u) (embed f - u) = 0 :=
      hπ_det u huB v hvB (embed f) hwB hdet
    have hw_eq : embed f = embed (l (f i₀)) := by
      rw [hline (f i₀)]
      ext j
      have hc0 : (v - u) i₀ * (embed f - u) j - (v - u) j * (embed f - u) i₀ = 0 := by
        rw [← coeff_detPoly e (v - u) (embed f - u) i₀ j, hzero, Polynomial.coeff_zero]
      have hvu0 : (v - u) i₀ = 1 := by
        simp only [u, v, embed, Pi.sub_apply]
        rw [l.apply_none a1 i₀ hi₀, l.apply_none a0 i₀ hi₀]
        simp [a0, a1]
      have hu0 : u i₀ = 0 := by
        simp only [u, embed]
        rw [l.apply_none a0 i₀ hi₀]
        simp [a0]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc0 ⊢
      have hvu0' : v i₀ - u i₀ = 1 := hvu0
      have hfu0 : embed f i₀ - u i₀ = ((f i₀ : ℕ) : ℝ) := by
        simp [embed, hu0]
      rw [hvu0', hfu0] at hc0
      linarith
    rw [hw_eq]
    exact Finset.mem_image.mpr ⟨f i₀, Finset.mem_univ _, rfl⟩
  · refine ⟨c, fun x hx => ?_⟩
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact hc a
