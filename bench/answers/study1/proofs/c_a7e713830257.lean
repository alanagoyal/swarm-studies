import FormalConjectures.ErdosProblems.«1090»
open Combinatorics

namespace Submission

lemma digit_fin : ∀ (n : ℕ) (c : Fin n → ℤ) (M : ℤ), 0 < M → (∀ i, |c i| < M) →
    ∑ i, c i * M ^ (i : ℕ) = 0 → ∀ i, c i = 0 := by
  intro n
  induction n with
  | zero => intro c M _ _ _ i; exact i.elim0
  | succ n ih =>
    intro c M hM hc h i
    have h' : c 0 + M * ∑ i : Fin n, c i.succ * M ^ (i : ℕ) = 0 := by
      rw [← h, Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h0 : c 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd _ (hc 0)
      exact ⟨-(∑ i : Fin n, c i.succ * M ^ (i : ℕ)), by linear_combination h'⟩
    have hrest : ∑ i : Fin n, c i.succ * M ^ (i : ℕ) = 0 := by
      rw [h0, zero_add] at h'
      rcases mul_eq_zero.mp h' with h1 | h1
      · omega
      · exact h1
    have := ih (fun i => c i.succ) M hM (fun i => hc _) hrest
    exact Fin.cases h0 (fun j => this j) i

lemma digit_iota {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (e' : ι → ℕ)
    (he : ∀ i, e' i = (e i : ℕ)) (c : ι → ℤ) (M : ℤ)
    (hM : 0 < M) (hc : ∀ i, |c i| < M) (h : ∑ i, c i * M ^ (e' i) = 0) : ∀ i, c i = 0 := by
  intro i
  have h2 : ∑ j : Fin n, c (e.symm j) * M ^ (j : ℕ) = 0 := by
    rw [← h, ← e.sum_comp]; simp [he]
  have := digit_fin n (fun j => c (e.symm j)) M hM (fun j => hc _) h2 (e i)
  simpa using this

def g1 {ι : Type*} [Fintype ι] {k : ℕ} (x : ι → Fin k) : ℤ := ∑ i, ((x i : ℕ) : ℤ)
def g2 {ι : Type*} [Fintype ι] {k : ℕ} (e : ι → ℕ) (M : ℤ) (x : ι → Fin k) : ℤ :=
  ∑ i, ((x i : ℕ) : ℤ) * M ^ (e i)
def F {ι : Type*} [Fintype ι] {k : ℕ} (e : ι → ℕ) (M : ℤ) (x : ι → Fin k) : Fin 2 → ℝ :=
  ![(g1 x : ℝ), (g2 e M x : ℝ)]
def sl {ι : Type*} {k : ℕ} (l : Line (Fin k) ι) (i : ι) : ℤ := if l.idxFun i = none then 1 else 0

lemma line_val {ι : Type*} {k : ℕ} (l : Line (Fin k) ι) (t0 t : Fin k) (ht0 : (t0 : ℕ) = 0)
    (i : ι) : ((l t i : ℕ) : ℤ) = ((l t0 i : ℕ) : ℤ) + (t : ℕ) * sl l i := by
  rw [Line.apply_def, Line.apply_def]
  unfold sl
  cases h : l.idxFun i <;> simp [h, ht0]

end Submission

open Submission in
theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  obtain ⟨ι, hι, HJ⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (ι ≃ Fin n) := ⟨_, ⟨Fintype.equivFin ι⟩⟩
  have hcard : Fintype.card ι = n := by simpa using Fintype.card_congr e
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = 2 * (n : ℤ) * k + k + 1 := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have hkM : (k : ℤ) ≤ M := by rw [hM]; linarith
  obtain ⟨e', he'⟩ : ∃ e' : ι → ℕ, ∀ i, e' i = (e i : ℕ) := ⟨_, fun _ => rfl⟩
  have hb : ∀ x : ι → Fin k, ∀ i, (0 : ℤ) ≤ ((x i : ℕ) : ℤ) ∧ ((x i : ℕ) : ℤ) < k :=
    fun x i => ⟨by positivity, by exact_mod_cast (x i).isLt⟩
  obtain ⟨G, hG⟩ : ∃ G : (ι → Fin k) → Fin 2 → ℝ, G = F e' M := ⟨_, rfl⟩
  have Finj : Function.Injective G := by
    intro x y hxy
    rw [hG] at hxy
    have h2 : (g2 e' M x : ℝ) = g2 e' M y := by
      have := congrFun hxy 1
      simpa [F] using this
    have h2' : g2 e' M x = g2 e' M y := by exact_mod_cast h2
    have hz := digit_iota e e' he' (fun i => ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)) M hMpos
      (fun i => by
        obtain ⟨a1, a2⟩ := hb x i
        obtain ⟨b1, b2⟩ := hb y i
        rw [abs_lt]; constructor <;> linarith)
      (by
        have : g2 e' M x - g2 e' M y = 0 := by rw [h2']; ring
        rw [← this]; unfold g2; rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring)
    funext i
    exact Fin.ext (by have := hz i; simp only [sub_eq_zero, Nat.cast_inj] at this; exact this)
  have hmemA : ∀ x : ι → Fin k, G x ∈ Finset.univ.image G :=
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨Finset.univ.image G, ?_⟩
  intro C
  obtain ⟨l, c, hl⟩ := HJ (fun x => C ⟨G x, hmemA x⟩)
  obtain ⟨t0, ht0⟩ : ∃ t0 : Fin k, (t0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i0, hi0⟩ := l.proper
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = ∑ i, sl l i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = ∑ i, sl l i * M ^ (e' i) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 2 → ℝ, d = ![(P : ℝ), (Q : ℝ)] := ⟨_, rfl⟩
  have hsum1 : ∀ t : Fin k, g1 (l t) = g1 (l t0) + (t : ℕ) * P := by
    intro t; unfold g1; rw [hP, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; exact line_val l t0 t ht0 i
  have hsum2 : ∀ t : Fin k, g2 e' M (l t) = g2 e' M (l t0) + (t : ℕ) * Q := by
    intro t; unfold g2; rw [hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [line_val l t0 t ht0 i]; ring
  have hF : ∀ t : Fin k, G (l t) = ((t : ℕ) : ℝ) • d + G (l t0) := by
    intro t; rw [hG]; funext j; fin_cases j
    · simp [F, hd, hsum1 t]; ring
    · simp [F, hd, hsum2 t]; ring
  have hlt : ∀ t : Fin k, l t i0 = t := by
    intro t; rw [Line.apply_def]; simp [hi0]
  have hinj : Function.Injective (fun t => G (l t)) := by
    intro t1 t2 h
    have := congrFun (Finj h) i0
    rwa [hlt, hlt] at this
  refine ⟨Finset.univ.image (fun t => G (l t)), ?_, ?_, ?_, ?_, c, ?_⟩
  · intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    exact hmemA _
  · rw [collinear_iff_of_mem (p₀ := G (l t0))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun t => G (l t)) (Finset.mem_univ t0)))]
    refine ⟨d, ?_⟩
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact ⟨(t : ℕ), by rw [hF t, vadd_eq_add]⟩
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · intro y hyA hyS
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hyA
    have hle : affineSpan ℝ ((Finset.univ.image (fun t => G (l t)) :
        Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ≤ AffineSubspace.mk' (G (l t0)) (ℝ ∙ d) := by
      rw [affineSpan_le]
      intro p hp
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', hF t, vsub_eq_sub, add_sub_cancel_right]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d)
    have hz := hle hyS
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hz
    obtain ⟨r, hr⟩ := hz
    rw [hG] at hr
    have h1 : (g1 z : ℝ) - g1 (l t0) = r * P := by
      have := congrFun hr 0; simp [F, hd] at this; linarith
    have h2 : (g2 e' M z : ℝ) - g2 e' M (l t0) = r * Q := by
      have := congrFun hr 1; simp [F, hd] at this; linarith
    have key : (g1 z - g1 (l t0)) * Q = (g2 e' M z - g2 e' M (l t0)) * P := by
      have : ((g1 z : ℝ) - g1 (l t0)) * Q = ((g2 e' M z : ℝ) - g2 e' M (l t0)) * P := by
        rw [h1, h2]; ring
      exact_mod_cast this
    obtain ⟨w, hw⟩ : ∃ w : ι → ℤ, ∀ i, w i = ((z i : ℕ) : ℤ) - ((l t0 i : ℕ) : ℤ) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = g1 z - g1 (l t0) := ⟨_, rfl⟩
    have hUw : U = ∑ i, w i := by
      rw [hU]; unfold g1; rw [← Finset.sum_sub_distrib]; simp [hw]
    have hVw : g2 e' M z - g2 e' M (l t0) = ∑ i, w i * M ^ (e' i) := by
      unfold g2; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
      rw [hw]; ring
    have hwb : ∀ i, |w i| ≤ k := by
      intro i; rw [hw]; obtain ⟨a1, a2⟩ := hb z i; obtain ⟨b1, b2⟩ := hb (l t0) i
      rw [abs_le]; constructor <;> linarith
    have hs : ∀ i, 0 ≤ sl l i ∧ sl l i ≤ 1 := by
      intro i; unfold sl; split_ifs <;> norm_num
    have hsi0 : sl l i0 = 1 := by simp [sl, hi0]
    have hUb : |U| ≤ n * k := by
      rw [hUw]
      calc |∑ i, w i| ≤ ∑ i, |w i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (k : ℤ) := Finset.sum_le_sum (fun i _ => hwb i)
        _ = n * k := by simp [Finset.sum_const, Finset.card_univ, hcard]
    have hP1 : 1 ≤ P := by
      rw [hP, ← hsi0]
      exact Finset.single_le_sum (fun i _ => (hs i).1) (Finset.mem_univ i0)
    have hPn : P ≤ n := by
      rw [hP]
      calc ∑ i, sl l i ≤ ∑ _i : ι, (1 : ℤ) := Finset.sum_le_sum (fun i _ => (hs i).2)
        _ = n := by simp [Finset.sum_const, Finset.card_univ, hcard]
    have hc0 := digit_iota e e' he' (fun i => U * sl l i - P * w i) M hMpos
      (fun i => by
        obtain ⟨s0, s1⟩ := hs i
        obtain ⟨u0, u1⟩ := abs_le.mp hUb
        obtain ⟨w0, w1⟩ := abs_le.mp (hwb i)
        have hk0 : (0 : ℤ) ≤ k := by positivity
        rw [abs_lt, hM]
        constructor
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ U + n * k by linarith) s0,
            mul_nonneg hnk (show (0:ℤ) ≤ 1 - sl l i by linarith),
            mul_nonneg (show (0:ℤ) ≤ P by linarith) (show (0:ℤ) ≤ k - w i by linarith),
            mul_nonneg (show (0:ℤ) ≤ n - P by linarith) hk0]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ n * k - U by linarith) s0,
            mul_nonneg hnk (show (0:ℤ) ≤ 1 - sl l i by linarith),
            mul_nonneg (show (0:ℤ) ≤ P by linarith) (show (0:ℤ) ≤ k + w i by linarith),
            mul_nonneg (show (0:ℤ) ≤ n - P by linarith) hk0])
      (by
        have e1 : ∑ i, (U * sl l i - P * w i) * M ^ (e' i)
            = U * (∑ i, sl l i * M ^ (e' i)) - P * (∑ i, w i * M ^ (e' i)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [e1, ← hQ, ← hVw, hU]
        linear_combination key)
    have hx0 : ((l t0 i0 : ℕ) : ℤ) = 0 := by rw [Line.apply_def]; simp [hi0, ht0]
    apply Finset.mem_image.mpr
    refine ⟨z i0, Finset.mem_univ _, ?_⟩
    show G (l (z i0)) = G z
    congr 1
    funext i
    apply Fin.ext
    have hcast : ((l (z i0) i : ℕ) : ℤ) = ((z i : ℕ) : ℤ) := by
      rw [line_val l t0 (z i0) ht0 i]
      have e1 : U * sl l i0 - P * w i0 = 0 := hc0 i0
      have e2 : U * sl l i - P * w i = 0 := hc0 i
      rw [hsi0, hw i0, hx0] at e1
      have h3 : P * (w i - ((z i0 : ℕ) : ℤ) * sl l i) = 0 := by
        linear_combination (-1 : ℤ) * e2 + (sl l i) * e1
      rcases mul_eq_zero.mp h3 with h4 | h4
      · omega
      · rw [hw i] at h4; linarith
    exact_mod_cast hcast
  · intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact hl t