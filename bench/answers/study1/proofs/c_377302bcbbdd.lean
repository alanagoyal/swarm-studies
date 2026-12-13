import FormalConjectures.ErdosProblems.«1090»
open Combinatorics

lemma baseB_zero (B : ℤ) (hB : 0 < B) : ∀ (n : ℕ) (d : Fin n → ℤ), (∀ j, |d j| < B) →
    ∑ j, d j * B ^ (j : ℕ) = 0 → ∀ j, d j = 0 := by
  intro n
  induction n with
  | zero => intro d _ _ j; exact j.elim0
  | succ n ih =>
    intro d hd hs
    rw [Fin.sum_univ_succ] at hs
    have h2 : ∑ j : Fin n, d j.succ * B ^ ((j.succ : Fin (n+1)) : ℕ) = B * ∑ j : Fin n, d j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp [Fin.val_succ, pow_succ]; ring
    rw [h2] at hs
    simp only [Fin.val_zero, pow_zero, mul_one] at hs
    have hdvd : B ∣ d 0 := ⟨-(∑ j : Fin n, d j.succ * B ^ (j : ℕ)), by linarith⟩
    have h0 : d 0 = 0 := by
      obtain ⟨q, hq⟩ := hdvd
      have := hd 0
      rw [hq, abs_mul, abs_of_pos hB] at this
      have : |q| < 1 := by nlinarith [abs_nonneg q]
      have : q = 0 := by rw [abs_lt] at this; omega
      simp [hq, this]
    have hrest : ∑ j : Fin n, d j.succ * B ^ (j : ℕ) = 0 := by
      rw [h0, zero_add] at hs
      rcases mul_eq_zero.mp hs with h | h
      · omega
      · exact h
    have := ih (fun j => d j.succ) (fun j => hd _) hrest
    intro j
    refine Fin.cases h0 (fun j => this j) j

lemma recover (k : ℕ) (ι : Type) [Fintype ι] (l : Line (Fin k) ι) (y : ι → Fin k)
   (n : ℕ) (hn : n = Fintype.card ι) (e : ι ≃ Fin n) (Bz : ℤ) (hB : Bz = 2 * n * k + 1)
   (z0 z1 : Fin k) (hz0 : (z0:ℕ) = 0) (hz1 : (z1 : ℕ) = 1)
   (hnone : ∀ i, l.idxFun i = none → ∀ x, l x i = x)
   (hsome : ∀ i b, l.idxFun i = some b → ∀ x, l x i = b)
   (Y N δ : ι → ℤ) (hY : ∀ i, Y i = ((y i : ℕ) : ℤ)) (hN : ∀ i, N i = ((l z0 i : ℕ) : ℤ))
   (hδ : ∀ i, δ i = ((l z1 i : ℕ) : ℤ) - ((l z0 i : ℕ) : ℤ))
   (m D : ℤ) (hm : m = ∑ i, δ i) (hD : D = ∑ i, (Y i - N i)) (c : ι → ℤ) (hc : ∀ i, c i = m * (Y i - N i) - D * δ i)
   (hkey : ∑ i, c i * Bz ^ (e i : ℕ) = 0) : ∃ x, l x = y := by
  have hδ01 : ∀ i, 0 ≤ δ i ∧ δ i ≤ 1 := by
    intro i
    rcases h : l.idxFun i with _ | b
    · rw [hδ, hnone i h, hnone i h]; omega
    · rw [hδ, hsome i b h, hsome i b h]; omega
  have hYN : ∀ i, |Y i - N i| ≤ k := by
    intro i; rw [hY, hN, abs_le]; have := (y i).2; have := (l z0 i).2; constructor <;> omega
  obtain ⟨i0, hi0⟩ := l.proper
  have hδi0 : δ i0 = 1 := by rw [hδ, hnone i0 hi0, hnone i0 hi0]; omega
  have hmpos : 0 < m := by
    rw [hm]
    calc (0:ℤ) < δ i0 := by omega
      _ ≤ ∑ i, δ i := Finset.single_le_sum (fun i _ => (hδ01 i).1) (Finset.mem_univ i0)
  have hmle : m ≤ n := by
    rw [hm]
    calc ∑ i, δ i ≤ ∑ _i : ι, (1:ℤ) := Finset.sum_le_sum (fun i _ => (hδ01 i).2)
      _ = n := by simp [hn]
  have hDle : |D| ≤ n * k := by
    rw [hD]
    calc |∑ i, (Y i - N i)| ≤ ∑ i, |Y i - N i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (k:ℤ) := Finset.sum_le_sum (fun i _ => hYN i)
      _ = n * k := by simp [hn]
  have hcB : ∀ i, |c i| < Bz := by
    intro i
    rw [hc]
    have h1 : |m * (Y i - N i)| ≤ n * k := by
      rw [abs_mul, abs_of_pos hmpos]
      have := hYN i
      have : (0:ℤ) ≤ |Y i - N i| := abs_nonneg _
      nlinarith
    have h2 : |D * δ i| ≤ n * k := by
      rw [abs_mul, abs_of_nonneg (hδ01 i).1]
      have := (hδ01 i)
      have : (0:ℤ) ≤ |D| := abs_nonneg _
      nlinarith
    calc |m * (Y i - N i) - D * δ i| ≤ |m * (Y i - N i)| + |D * δ i| := abs_sub _ _
      _ < Bz := by rw [hB]; linarith
  have hsum' : ∑ j : Fin n, c (e.symm j) * Bz ^ (j : ℕ) = 0 := by
    rw [← hkey, ← Equiv.sum_comp e.symm (fun i => c i * Bz ^ (e i : ℕ))]
    simp
  have hBpos : 0 < Bz := by rw [hB]; positivity
  have hall := baseB_zero Bz hBpos n (fun j => c (e.symm j)) (fun j => hcB _) hsum'
  have hc0 : ∀ i, c i = 0 := fun i => by simpa using hall (e i)
  refine ⟨y i0, ?_⟩
  funext i
  rcases h : l.idxFun i with _ | b
  · rw [hnone i h]
    have a1 := hc0 i; have a2 := hc0 i0
    rw [hc] at a1 a2
    have d1 : δ i = 1 := by rw [hδ, hnone i h, hnone i h]; omega
    have n1 : N i = 0 := by rw [hN, hnone i h]; omega
    have n2 : N i0 = 0 := by rw [hN, hnone i0 hi0]; omega
    rw [d1, n1] at a1; rw [hδi0, n2] at a2
    have : m * Y i0 = m * Y i := by linarith
    have := mul_left_cancel₀ hmpos.ne' this
    rw [hY, hY] at this
    exact Fin.ext (by exact_mod_cast this)
  · rw [hsome i b h]
    have a1 := hc0 i
    rw [hc] at a1
    have d0 : δ i = 0 := by rw [hδ, hsome i b h, hsome i b h]; omega
    have n1 : N i = b := by rw [hN, hsome i b h]
    rw [d0, n1] at a1
    have : m * (Y i - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · omega
    · rw [hY] at h'
      exact Fin.ext (by omega)

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨ι, hι, hHJ⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  set n := Fintype.card ι with hn
  let e := Fintype.equivFin ι
  let B : ℕ := 2 * n * k + 1
  let F : (ι → Fin k) → (Fin 2 → ℝ) := fun y => ![∑ i, ((y i : ℕ) : ℝ), ∑ i, ((y i : ℕ) : ℝ) * (B:ℝ) ^ ((e i : ℕ))]
  refine ⟨Finset.univ.image F, ?_⟩
  intro C
  obtain ⟨l, c, hc⟩ := hHJ (fun y => C ⟨F y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  let z0 : Fin k := ⟨0, by omega⟩
  let z1 : Fin k := ⟨1, by omega⟩
  let P := F (l z0)
  let w := F (l z1) - F (l z0)
  have hnone : ∀ i, l.idxFun i = none → ∀ x, l x i = x := by
    intro i h x; rw [Line.apply_def]; simp [h]
  have hsome : ∀ i b, l.idxFun i = some b → ∀ x, l x i = b := by
    intro i b h x; rw [Line.apply_def]; simp [h]
  have hcoord : ∀ x i, ((l x i : ℕ) : ℝ) = ((l z0 i : ℕ):ℝ) + (x:ℕ) * (((l z1 i:ℕ):ℝ) - ((l z0 i:ℕ):ℝ)) := by
    intro x i
    rw [Line.apply_def, Line.apply_def, Line.apply_def]
    cases h : l.idxFun i <;> simp [h, z0, z1]
  have hsum : ∀ (x : Fin k) (g : ι → ℝ), ∑ i, ((l x i : ℕ) : ℝ) * g i = ∑ i, ((l z0 i : ℕ):ℝ) * g i + (x:ℕ) * (∑ i, ((l z1 i : ℕ):ℝ) * g i - ∑ i, ((l z0 i : ℕ):ℝ) * g i) := by
    intro x g
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [hcoord x i]; ring
  have hlin : ∀ x : Fin k, F (l x) = ((x : ℕ) : ℝ) • w + P := by
    intro x
    funext j
    fin_cases j
    · have := hsum x (fun _ => 1)
      simp only [mul_one] at this
      simp only [F, w, P, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
      linarith
    · have := hsum x (fun i => (B:ℝ) ^ ((e i : ℕ)))
      simp only [F, w, P, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.zero_eta, Fin.mk_one]
      linarith
  have hw0 : 0 < w 0 := by
    obtain ⟨i0, hi0⟩ := l.proper
    have : w 0 = ∑ i, (((l z1 i:ℕ):ℝ) - ((l z0 i:ℕ):ℝ)) := by
      simp [w, F, Finset.sum_sub_distrib]
    rw [this]
    have hnn : ∀ i, 0 ≤ (((l z1 i:ℕ):ℝ) - ((l z0 i:ℕ):ℝ)) := by
      intro i; rw [Line.apply_def, Line.apply_def]; cases h : l.idxFun i <;> simp [h, z0, z1]
    have h1 : (((l z1 i0:ℕ):ℝ) - ((l z0 i0:ℕ):ℝ)) = 1 := by
      rw [Line.apply_def, Line.apply_def]; simp [hi0, z0, z1]
    calc (0:ℝ) < 1 := one_pos
      _ = _ := h1.symm
      _ ≤ _ := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)
  have hgen : ∀ y : ι → Fin k, F y - P ∈ (ℝ ∙ w) → ∃ x, l x = y := by
    intro y hy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    simp only [F, w, P, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    let Y : ι → ℤ := fun i => ((y i : ℕ) : ℤ)
    let N : ι → ℤ := fun i => ((l z0 i : ℕ) : ℤ)
    let δ : ι → ℤ := fun i => ((l z1 i : ℕ) : ℤ) - ((l z0 i : ℕ) : ℤ)
    let Bz : ℤ := (B : ℤ)
    let m := ∑ i, δ i
    let D := ∑ i, (Y i - N i)
    let c : ι → ℤ := fun i => m * (Y i - N i) - D * δ i
    have hR : ∑ i, ((∑ j, (((l z1 j : ℕ):ℝ) - ((l z0 j : ℕ):ℝ))) * (((y i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ))
        - (∑ j, (((y j : ℕ):ℝ) - ((l z0 j : ℕ):ℝ))) * (((l z1 i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ))) * (B:ℝ)^(e i : ℕ) = 0 := by
      have e1 : ∑ j, (((y j : ℕ):ℝ) - ((l z0 j : ℕ):ℝ)) = a * ∑ j, (((l z1 j : ℕ):ℝ) - ((l z0 j : ℕ):ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
      have e2 : ∑ i, (((y i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ)) * (B:ℝ)^(e i : ℕ) = a * ∑ i, (((l z1 i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ)) * (B:ℝ)^(e i : ℕ) := by
        simp only [sub_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; linarith
      have e3 : ∀ (A Dd : ℝ), ∑ i, (A * (((y i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ)) - Dd * (((l z1 i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ))) * (B:ℝ)^(e i : ℕ)
          = A * ∑ i, (((y i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ)) * (B:ℝ)^(e i : ℕ) - Dd * ∑ i, (((l z1 i : ℕ):ℝ) - ((l z0 i : ℕ):ℝ)) * (B:ℝ)^(e i : ℕ) := by
        intro A Dd
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [e3, e2, e1]; ring
    have hkey : ∑ i, c i * Bz ^ (e i : ℕ) = 0 := by
      simp only [c, m, D, δ, Y, N, Bz]
      exact_mod_cast hR
    exact recover k ι l y n rfl e Bz (by simp [Bz, B]) z0 z1 rfl rfl hnone hsome Y N δ
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) m D rfl rfl c (fun _ => rfl) hkey
  refine ⟨(Finset.univ.image F).filter (fun p => p - P ∈ (ℝ ∙ w)), Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨P, w, ?_⟩
    intro p hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp.2
    exact ⟨a, by rw [vadd_eq_add, ha]; abel⟩
  · have hinj : Function.Injective (fun x : Fin k => F (l x)) := by
      intro x x' hxx
      have := congrFun hxx 0
      simp only at this
      rw [hlin x, hlin x'] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_left_inj] at this
      have := mul_right_cancel₀ hw0.ne' this
      exact Fin.ext (by exact_mod_cast this)
    calc k = (Finset.univ.image (fun x : Fin k => F (l x))).card := by rw [Finset.card_image_of_injective _ hinj]; simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨x, rfl⟩ := hp
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [hlin x, add_sub_cancel_right]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · intro y hy hspan
    have hle : affineSpan ℝ (((Finset.univ.image F).filter (fun p => p - P ∈ (ℝ ∙ w)) : Finset _) : Set (Fin 2 → ℝ)) ≤ AffineSubspace.mk' P (ℝ ∙ w) := by
      rw [affineSpan_le]
      intro p hp
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      exact hp.2
    have := hle hspan
    rw [AffineSubspace.mem_mk'] at this
    exact Finset.mem_filter.mpr ⟨hy, this⟩
  · refine ⟨c, ?_⟩
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hp'.1
    obtain ⟨x, hx⟩ := hgen y hp'.2
    have := hc x
    subst hx
    exact this
