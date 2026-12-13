import FormalConjectures.ErdosProblems.«966»

open Combinatorics

namespace Sub966

noncomputable def enc (k n : ℕ) (w : Fin n → Fin k) : ℕ :=
  ∑ i : Fin n, (w i : ℕ) * (k ^ 2) ^ (i : ℕ)

lemma enc_succ (k n : ℕ) (w : Fin (n+1) → Fin k) :
    enc k (n+1) w = (w 0 : ℕ) + k ^ 2 * enc k n (Fin.tail w) := by
  unfold enc
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.tail, Fin.val_succ, pow_succ]
    ring

lemma split_eq (B a c x y : ℕ) (ha : a < B) (hc : c < B) (h : a + B * x = c + B * y) :
    a = c ∧ x = y := by
  have hB : 0 < B := by omega
  have h1 := congrArg (· % B) h
  have h2 := congrArg (· / B) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h1
  simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc] at h2
  exact ⟨h1, by simpa using h2⟩

lemma key (k : ℕ) (hk : 1 ≤ k) : ∀ (n : ℕ) (u w v : Fin n → Fin k),
    k * enc k n u + enc k n w = k * enc k n w + enc k n v → enc k n w = enc k n v := by
  intro n
  induction n with
  | zero => intro u w v _; simp [enc]
  | succ n ih =>
    intro u w v h
    rw [enc_succ, enc_succ, enc_succ] at h
    rw [enc_succ, enc_succ]
    have hu := (u 0).isLt
    have hw := (w 0).isLt
    have hv := (v 0).isLt
    set u0 : ℕ := (u 0 : ℕ)
    set w0 : ℕ := (w 0 : ℕ)
    set v0 : ℕ := (v 0 : ℕ)
    set U := enc k n (Fin.tail u)
    set W := enc k n (Fin.tail w)
    set V := enc k n (Fin.tail v)
    have h1 : (k * u0 + w0) + k^2 * (k * U + W) = (k * w0 + v0) + k^2 * (k * W + V) := by
      calc (k * u0 + w0) + k^2 * (k * U + W) = k * (u0 + k^2 * U) + (w0 + k^2 * W) := by ring
      _ = k * (w0 + k^2 * W) + (v0 + k^2 * V) := h
      _ = (k * w0 + v0) + k^2 * (k * W + V) := by ring
    have b1 : k * u0 + w0 < k^2 := by
      nlinarith [Nat.mul_le_mul_left k (show u0 + 1 ≤ k from hu)]
    have b2 : k * w0 + v0 < k^2 := by
      nlinarith [Nat.mul_le_mul_left k (show w0 + 1 ≤ k from hw)]
    obtain ⟨e1, e2⟩ := split_eq _ _ _ _ _ b1 b2 h1
    have hWV : W = V := ih _ _ _ e2
    have e3 : w0 = v0 := by
      have h5 : (w0 + k * u0) % k = (v0 + k * w0) % k := by rw [add_comm w0, add_comm v0, e1]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hv] at h5
      exact h5
    rw [e3, hWV]

lemma apfree (k n : ℕ) (hk : 2 ≤ k) (S : Set ℕ) (hS : S ⊆ Set.range (enc k n)) :
    S.IsAPOfLengthFree ((k : ℕ∞) + 1) := by
  intro t ht hap
  exfalso
  obtain ⟨a, d, hcard, hset⟩ := hap
  have mem : ∀ m : ℕ, m < k + 1 → a + m * d ∈ t := by
    intro m hm
    rw [hset]
    exact ⟨m, by exact_mod_cast hm, by simp [smul_eq_mul]⟩
  obtain ⟨w, hw⟩ := hS (ht (mem 0 (by omega)))
  obtain ⟨u, hu⟩ := hS (ht (mem 1 (by omega)))
  obtain ⟨v, hv⟩ := hS (ht (mem k (by omega)))
  have h0 := key k (by omega) n u w v (by rw [hw, hu, hv]; ring)
  rw [hw, hv] at h0
  have h2 : k * d = 0 := by linarith
  have hd : d = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · omega
    · exact h
  subst hd
  have ht1 : t = {a} := by
    rw [hset]; ext x
    simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k + 1 by omega), rfl⟩
  rw [ht1] at hcard
  have h1 : ENat.card ({a} : Set ℕ) = 1 := by simp
  rw [h1] at hcard
  have : ((1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by push_cast; exact hcard
  have := Nat.cast_injective this
  omega

lemma ap_range (k P D : ℕ) (hD : 0 < D) :
    (Set.range (fun x : Fin k => P + (x : ℕ) * D)).IsAPOfLength (k : ℕ∞) := by
  have hinj : Function.Injective (fun x : Fin k => P + (x : ℕ) * D) := by
    intro x y hxy
    have : (x : ℕ) * D = (y : ℕ) * D := Nat.add_left_cancel hxy
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hD this)
  refine ⟨P, D, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective _ hinj).symm]
    simp
  · ext y
    simp only [Set.mem_range, Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by exact_mod_cast x.isLt, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩

theorem main (k r : ℕ) (hk : 2 ≤ k) : ∃ A : Set ℕ, A.IsAPOfLengthFree (k + 1) ∧
      ∀ coloring : A → Fin r, ContainsMonoAPofLength coloring k := by
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let enc' : (ι → Fin k) → ℕ := fun w => enc k n (w ∘ e.symm)
  refine ⟨Set.range enc', apfree k n hk _ ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩
  · intro coloring
    obtain ⟨l, c, hl⟩ := hHJ (fun w => coloring ⟨enc' w, w, rfl⟩)
    refine ⟨c, Set.range (fun x : Fin k => (⟨enc' (l x), l x, rfl⟩ : Set.range enc')), ?_, ?_⟩
    · have hk0 : 0 < k := by omega
      let P : ℕ := ∑ i : Fin n,
        (((l.idxFun (e.symm i)).map (fun a : Fin k => (a:ℕ))).getD 0) * (k^2) ^ (i:ℕ)
      let D : ℕ := ∑ i : Fin n, (if l.idxFun (e.symm i) = none then (k^2) ^ (i:ℕ) else 0)
      have formula : ∀ x : Fin k, enc' (l x) = P + (x:ℕ) * D := by
        intro x
        simp only [enc', enc, P, D]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Function.comp_apply, Line.apply_def]
        cases h : l.idxFun (e.symm i) <;> simp
      have hD : 0 < D := by
        obtain ⟨j, hj⟩ := l.proper
        have h1 := Finset.single_le_sum
          (f := fun i : Fin n => (if l.idxFun (e.symm i) = none then (k^2) ^ (i:ℕ) else 0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e j))
        simp only [Equiv.symm_apply_apply, hj, if_true] at h1
        have : 0 < (k^2) ^ ((e j : ℕ)) := pow_pos (pow_pos hk0 2) _
        exact lt_of_lt_of_le this h1
      convert ap_range k P D hD using 1
      rw [← Set.range_comp]
      congr 1
      funext x
      exact formula x
    · rintro _ ⟨x, rfl⟩
      exact hl x

end Sub966

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk _
  exact Sub966.main k r hk