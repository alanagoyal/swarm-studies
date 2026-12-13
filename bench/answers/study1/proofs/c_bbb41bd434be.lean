import FormalConjectures.ErdosProblems.«1090»
open Combinatorics

namespace Sub1090

lemma baseN (N : ℕ) : ∀ (n : ℕ) (c : Fin n → ℤ), (∀ j, |c j| < N) →
    ∑ j, c j * (N:ℤ)^(j:ℕ) = 0 → ∀ j, c j = 0 := by
  intro n
  induction n with
  | zero => intro c _ _ j; exact j.elim0
  | succ n ih =>
    intro c hc h j
    rw [Fin.sum_univ_succ] at h
    have hN : (0:ℤ) < N := lt_of_le_of_lt (abs_nonneg _) (hc 0)
    have h2 : ∑ j : Fin n, c j.succ * (N:ℤ)^((j.succ : Fin (n+1)) : ℕ)
        = (N:ℤ) * ∑ j : Fin n, c j.succ * (N:ℤ)^(j:ℕ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Fin.val_succ, pow_succ]; ring
    have h3 : c 0 * (N:ℤ)^((0 : Fin (n+1)) : ℕ) = c 0 := by simp
    rw [h2, h3] at h
    have h0 : c 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hc 0)
      exact ⟨-(∑ j : Fin n, c j.succ * (N:ℤ)^(j:ℕ)), by linarith⟩
    rw [h0, zero_add] at h
    have hR : ∑ j : Fin n, c j.succ * (N:ℤ)^(j:ℕ) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (ne_of_gt hN)
      · exact h
    have := ih (fun j => c j.succ) (fun j => hc _) hR
    exact Fin.cases h0 (fun j => this j) j

lemma rigid {ι : Type} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι)) (k N : ℕ)
    (hN : 2 * Fintype.card ι * k < N) (z x : ι → Fin k) (d : ι → ℤ)
    (hd : ∀ i, d i = 0 ∨ d i = 1) (t : ℝ)
    (h1 : t * ∑ i, (d i : ℝ) = ∑ i, ((z i : ℕ) : ℝ) - ∑ i, ((x i : ℕ) : ℝ))
    (h2 : t * ∑ i, (d i : ℝ) * (N:ℝ)^(σ i : ℕ) =
      ∑ i, ((z i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ) - ∑ i, ((x i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ)) :
    ∀ i, (∑ j, (((z j : ℕ) : ℤ) - ((x j : ℕ) : ℤ))) * d i =
      (∑ j, d j) * (((z i : ℕ) : ℤ) - ((x i : ℕ) : ℤ)) := by
  set e : ι → ℤ := fun j => ((z j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) with he_def
  set E := ∑ j, e j with hE_def
  set s := ∑ j, d j with hs_def
  set D := ∑ i, d i * (N:ℤ)^(σ i : ℕ) with hD_def
  set P := ∑ i, e i * (N:ℤ)^(σ i : ℕ) with hP_def
  have hER : (E : ℝ) = ∑ i, ((z i : ℕ) : ℝ) - ∑ i, ((x i : ℕ) : ℝ) := by
    simp [hE_def, he_def, Finset.sum_sub_distrib]
  have hPR : (P : ℝ) = ∑ i, ((z i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ) - ∑ i, ((x i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ) := by
    simp [hP_def, he_def, sub_mul, Finset.sum_sub_distrib]
  have hsR : (s : ℝ) = ∑ i, (d i : ℝ) := by simp [hs_def]
  have hDR : (D : ℝ) = ∑ i, (d i : ℝ) * (N:ℝ)^(σ i : ℕ) := by simp [hD_def]
  have hreal : (E:ℝ) * (D:ℝ) - (s:ℝ) * (P:ℝ) = 0 := by
    rw [hER, hDR, hPR, hsR, ← h1, ← h2]; ring
  have hint : E * D - s * P = 0 := by
    have : ((E * D - s * P : ℤ) : ℝ) = 0 := by push_cast; exact hreal
    exact_mod_cast this
  set c : ι → ℤ := fun i => E * d i - s * e i with hc_def
  have hsum : ∑ i, c i * (N:ℤ)^(σ i : ℕ) = 0 := by
    rw [← hint, hD_def, hP_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; simp only [hc_def]; ring
  have he : ∀ j, |e j| ≤ k := by
    intro j
    have := (z j).isLt; have := (x j).isLt
    simp only [he_def]
    rw [abs_le]; constructor <;> omega
  have hE : |E| ≤ (Fintype.card ι) * k := by
    calc |E| ≤ ∑ j, |e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, (k:ℤ) := Finset.sum_le_sum (fun j _ => he j)
      _ = (Fintype.card ι) * k := by simp
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => by rcases hd i with h | h <;> simp [h])
  have hsn : s ≤ (Fintype.card ι) := by
    calc s ≤ ∑ _j : ι, (1:ℤ) := Finset.sum_le_sum (fun i _ => by rcases hd i with h | h <;> simp [h])
      _ = (Fintype.card ι) := by simp
  have hNz : (2 * (Fintype.card ι) * k : ℤ) < N := by exact_mod_cast hN
  have hc : ∀ i, |c i| < N := by
    intro i
    have hdi : |d i| ≤ 1 := by rcases hd i with h | h <;> simp [h]
    have h1' : |E * d i| ≤ (Fintype.card ι) * k := by
      rw [abs_mul]
      calc |E| * |d i| ≤ |E| * 1 := mul_le_mul_of_nonneg_left hdi (abs_nonneg _)
        _ ≤ (Fintype.card ι) * k := by linarith
    have h2' : |s * e i| ≤ (Fintype.card ι) * k := by
      rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul hsn (he i) (abs_nonneg _) (by positivity)
    calc |c i| = |E * d i - s * e i| := rfl
      _ ≤ |E * d i| + |s * e i| := abs_sub _ _
      _ < N := by linarith
  have hsumF : ∑ j : Fin (Fintype.card ι), c (σ.symm j) * (N:ℤ)^(j:ℕ) = 0 := by
    have := σ.symm.sum_comp (fun i => c i * (N:ℤ)^(σ i : ℕ))
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; exact hsum
  have hc0 := baseN N (Fintype.card ι) (fun j => c (σ.symm j)) (fun j => hc _) hsumF
  intro i
  have := hc0 (σ i)
  simp only [Equiv.symm_apply_apply, hc_def] at this
  linarith

noncomputable def proj {ι : Type} [Fintype ι] (σ : ι ≃ Fin (Fintype.card ι)) (N k : ℕ)
    (z : ι → Fin k) : Fin 2 → ℝ :=
  ![∑ i, ((z i : ℕ) : ℝ), ∑ i, ((z i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ)]

theorem main (k : ℕ) (hk : 3 ≤ k) :
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  classical
  obtain ⟨ι, hι, HJ⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  set σ := Fintype.equivFin ι
  set N : ℕ := 2 * Fintype.card ι * k + 1 with hNdef
  have hN : 2 * Fintype.card ι * k < N := by omega
  refine ⟨Finset.univ.image (proj σ N k), fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := HJ (fun z => C ⟨proj σ N k z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  set a0 : Fin k := ⟨0, by omega⟩ with ha0
  set d : ι → ℤ := fun i => if l.idxFun i = none then 1 else 0 with hd_def
  set v : Fin 2 → ℝ := ![∑ i, (d i : ℝ), ∑ i, (d i : ℝ) * (N:ℝ)^(σ i : ℕ)] with hv
  have hpt : ∀ (a : Fin k) (i : ι), (((l a i : Fin k) : ℕ) : ℝ)
      = ((l a0 i : ℕ) : ℝ) + ((a : ℕ) : ℝ) * (d i : ℝ) := by
    intro a i
    simp only [Line.apply_def, hd_def]
    rcases h : l.idxFun i with _ | b
    · simp [ha0]
    · simp
  have hpar : ∀ a : Fin k, proj σ N k (l a) = proj σ N k (l a0) + ((a:ℕ):ℝ) • v := by
    intro a
    funext j
    fin_cases j
    · simp only [proj, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hpt a i)
    · simp only [proj, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hpt a i]; ring
  have hd1 : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i; simp only [hd_def]; split_ifs <;> simp
  obtain ⟨i0, hi0⟩ := l.proper
  have hdi0 : d i0 = 1 := by simp [hd_def, hi0]
  have hsZ : (1:ℤ) ≤ ∑ i, d i := by
    have := Finset.single_le_sum (f := fun i => d i)
      (fun i _ => by rcases hd1 i with h | h <;> simp [h]) (Finset.mem_univ i0)
    simpa [hdi0] using this
  have hs_pos : (0:ℝ) < ∑ i, (d i : ℝ) := by
    have : ((∑ i, d i : ℤ) : ℝ) ≥ 1 := by exact_mod_cast hsZ
    push_cast at this; linarith
  have hv0 : v 0 = ∑ i, (d i : ℝ) := by simp [hv]
  have hinj : Function.Injective (fun a : Fin k => proj σ N k (l a)) := by
    intro a b hab
    have h0 := congrFun (hpar a) 0
    have h0' := congrFun (hpar b) 0
    simp only at hab
    rw [hab] at h0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv0] at h0 h0'
    have h00 := h0.symm.trans h0'
    have : ((a:ℕ):ℝ) = ((b:ℕ):ℝ) :=
      mul_right_cancel₀ (ne_of_gt hs_pos) (add_left_cancel h00)
    exact Fin.ext (by exact_mod_cast this)
  set S := Finset.univ.image (fun a : Fin k => proj σ N k (l a)) with hS
  have hSA : S ⊆ Finset.univ.image (proj σ N k) := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨S, hSA, ?_, ?_, ?_, ?_⟩
  · have hmem : proj σ N k (l a0) ∈ (S : Set (Fin 2 → ℝ)) := by
      rw [Finset.mem_coe]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [collinear_iff_of_mem hmem]
    refine ⟨v, fun p hp => ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact ⟨((a:ℕ):ℝ), by rw [hpar a, vadd_eq_add, add_comm]⟩
  · rw [hS, Finset.card_image_of_injective _ hinj]; simp
  · intro y hy hyS
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    have hle : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' (proj σ N k (l a0)) (ℝ ∙ v) := by
      rw [affineSpan_le]
      intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
      exact ⟨((a:ℕ):ℝ), by rw [hpar a, vsub_eq_sub]; abel⟩
    have hz := hle hyS
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hz
    obtain ⟨t, ht⟩ := hz
    rw [vsub_eq_sub] at ht
    have h1 : t * ∑ i, (d i : ℝ) = ∑ i, ((z i : ℕ) : ℝ) - ∑ i, ((l a0 i : ℕ) : ℝ) := by
      have := congrFun ht 0
      simpa [proj, hv] using this
    have h2 : t * ∑ i, (d i : ℝ) * (N:ℝ)^(σ i : ℕ) =
        ∑ i, ((z i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ) - ∑ i, ((l a0 i : ℕ) : ℝ) * (N:ℝ)^(σ i : ℕ) := by
      have := congrFun ht 1
      simpa [proj, hv] using this
    have key := rigid σ k N hN z (l a0) d hd1 t h1 h2
    have hzl : z = l (z i0) := by
      funext i
      apply Fin.ext
      have ki := key i
      have ki0 := key i0
      rw [hdi0] at ki0
      have hx0 : ((l a0 i0 : Fin k) : ℕ) = 0 := by
        simp [hi0, ha0]
      rcases h : l.idxFun i with _ | b
      · have hdi : d i = 1 := by simp [hd_def, h]
        have hxi : ((l a0 i : Fin k) : ℕ) = 0 := by simp [h, ha0]
        have hg : l (z i0) i = z i0 := by simp [h]
        rw [hdi] at ki
        have := ki.symm.trans ki0
        have h3 := mul_left_cancel₀ (by omega : (∑ j, d j) ≠ 0) this
        rw [hxi, hx0] at h3
        rw [hg]
        omega
      · have hdi : d i = 0 := by simp [hd_def, h]
        have hxi : ((l a0 i : Fin k) : ℕ) = b := by simp [h]
        have hg : l (z i0) i = b := by simp [h]
        rw [hdi, mul_zero] at ki
        have h3 := (mul_eq_zero.mp ki.symm).resolve_left (by omega)
        rw [hxi] at h3
        rw [hg]
        omega
    rw [hzl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · refine ⟨c, fun x hx => ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hl a

end Sub1090

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  exact Sub1090.main k hk