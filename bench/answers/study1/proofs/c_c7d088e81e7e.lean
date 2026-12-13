import FormalConjectures.ErdosProblems.«966»

open Combinatorics

lemma digits_unique (B : ℕ) (hB : 0 < B) : ∀ (n : ℕ) (c c' : Fin n → ℕ), (∀ i, c i < B) → (∀ i, c' i < B) →
    ∑ i, c i * B ^ (i : ℕ) = ∑ i, c' i * B ^ (i : ℕ) → ∀ i, c i = c' i := by
  intro n
  induction n with
  | zero => intro c c' _ _ _ i; exact i.elim0
  | succ n ih =>
    intro c c' hc hc' h i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have e1 : ∑ x : Fin n, c x.succ * (B ^ (x:ℕ) * B) = B * ∑ x : Fin n, c x.succ * B ^ (x:ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    have e2 : ∑ x : Fin n, c' x.succ * (B ^ (x:ℕ) * B) = B * ∑ x : Fin n, c' x.succ * B ^ (x:ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [e1, e2] at h
    have h0 : c 0 = c' 0 := by
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0), Nat.mod_eq_of_lt (hc' 0)] at this
      exact this
    rw [h0] at h
    have h1 := Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have := ih (fun j => c j.succ) (fun j => c' j.succ) (fun j => hc _) (fun j => hc' _) h1
    exact Fin.cases h0 (fun j => this j) i

lemma digits_unique' {ι : Type} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) (B : ℕ) (hB : 0 < B)
    (c c' : ι → ℕ) (hc : ∀ i, c i < B) (hc' : ∀ i, c' i < B)
    (h : ∑ i, c i * B ^ (e i : ℕ) = ∑ i, c' i * B ^ (e i : ℕ)) : ∀ i, c i = c' i := by
  have key : ∀ f : ι → ℕ, ∑ i, f i * B ^ (e i : ℕ) = ∑ j : Fin n, f (e.symm j) * B ^ (j : ℕ) := by
    intro f
    rw [← Equiv.sum_comp e (fun j => f (e.symm j) * B ^ (j:ℕ))]
    simp
  rw [key, key] at h
  have := digits_unique B hB n _ _ (fun j => hc _) (fun j => hc' _) h
  intro i
  simpa using this (e i)

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨ι, hι, hHJ⟩ := Line.exists_mono_in_high_dimension (Fin (m+2)) (Fin r)
  let e := Fintype.equivFin ι
  let B := (m+2) * (m+2)
  have hB : 0 < B := by positivity
  let φ : (ι → Fin (m+2)) → ℕ := fun x => ∑ i, (x i : ℕ) * B ^ (e i : ℕ)
  refine ⟨Set.range φ, ?_, ?_⟩
  · intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, hset⟩ := hAP
    have mem : ∀ n : ℕ, n < m + 3 → a + n • d ∈ t := by
      intro n hn; rw [hset]; exact ⟨n, by push_cast; exact_mod_cast hn, rfl⟩
    obtain ⟨x0, hx0⟩ := ht (mem 0 (by omega))
    obtain ⟨x1, hx1⟩ := ht (mem 1 (by omega))
    obtain ⟨xk, hxk⟩ := ht (mem (m+2) (by omega))
    simp only [zero_smul, add_zero, one_smul, smul_eq_mul] at hx0 hx1 hxk
    have hsum : ∑ i, ((m+2) * (x1 i : ℕ)) * B ^ (e i : ℕ)
        = ∑ i, ((m+1) * (x0 i : ℕ) + (xk i : ℕ)) * B ^ (e i : ℕ) := by
      have l1 : ∑ i, ((m+2) * (x1 i : ℕ)) * B ^ (e i : ℕ) = (m+2) * φ x1 := by
        simp only [φ, Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
      have l2 : ∑ i, ((m+1) * (x0 i : ℕ) + (xk i : ℕ)) * B ^ (e i : ℕ) = (m+1) * φ x0 + φ xk := by
        simp only [φ, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [l1, l2, hx0, hx1, hxk]; ring
    have hdig := digits_unique' e B hB _ _
      (fun i => by have := (x1 i).isLt; show _ < (m+2)*(m+2); nlinarith)
      (fun i => by have := (x0 i).isLt; have := (xk i).isLt; show _ < (m+2)*(m+2); nlinarith) hsum
    have hx : x1 = x0 := by
      funext i
      apply Fin.ext
      have h := hdig i
      have := (x0 i).isLt; have := (xk i).isLt; have := (x1 i).isLt
      rcases lt_trichotomy (x1 i : ℕ) (x0 i) with hlt | heq | hgt
      · exfalso; nlinarith
      · exact heq
      · exfalso; nlinarith
    rw [hx, hx0] at hx1
    have hd : d = 0 := by omega
    have hsub : t ⊆ {a} := by
      rw [hset]; rintro x ⟨n, _, rfl⟩; simp [hd]
    have h2 : t.encard ≤ 1 := (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton])
    have h3 : t.encard = ((m + 3 : ℕ) : ℕ∞) := by
      have : t.encard = _ := hcard
      rw [this]; push_cast; ring
    rw [h3] at h2
    have : m + 3 ≤ 1 := by exact_mod_cast h2
    omega
  · intro coloring
    obtain ⟨l, c, hl⟩ := hHJ (fun x => coloring ⟨φ x, x, rfl⟩)
    let a : ℕ := ∑ i, ((l.idxFun i).getD 0 : ℕ) * B ^ (e i : ℕ)
    let D : ℕ := ∑ i, (if l.idxFun i = none then 1 else 0) * B ^ (e i : ℕ)
    have hφ : ∀ j : Fin (m+2), φ (l j) = a + (j : ℕ) * D := by
      intro j
      simp only [φ, a, D, Line.apply_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      cases h : l.idxFun i <;> simp [h]
    have hD : 0 < D := by
      obtain ⟨i0, hi0⟩ := l.proper
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (if l.idxFun i = none then 1 else 0) * B ^ (e i : ℕ))
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i0))
      simp [hi0]; positivity
    refine ⟨c, Set.range (fun j : Fin (m+2) => (⟨φ (l j), l j, rfl⟩ : Set.range φ)), ?_, ?_⟩
    · have hS : ((fun x : Set.range φ => (x : ℕ)) '' Set.range (fun j : Fin (m+2) => (⟨φ (l j), l j, rfl⟩ : Set.range φ)))
          = {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < ((m+2 : ℕ) : ℕ∞)), a + n • D = x} := by
        ext x; constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j, by exact_mod_cast j.isLt, by simp [hφ, smul_eq_mul]⟩
        · rintro ⟨n, hn, rfl⟩
          have hn' : n < m + 2 := by exact_mod_cast hn
          exact ⟨_, ⟨⟨n, hn'⟩, rfl⟩, by simp [hφ, smul_eq_mul]⟩
      refine ⟨a, D, ?_, hS⟩
      show Set.encard _ = _
      rw [hS]
      have hF : {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < ((m+2 : ℕ) : ℕ∞)), a + n • D = x}
          = (((Finset.range (m+2)).image (fun n => a + n * D) : Finset ℕ) : Set ℕ) := by
        ext x; simp only [Set.mem_setOf_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
          Set.mem_Iio, smul_eq_mul, Nat.cast_lt, exists_prop]
      rw [hF, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_range]
      intro p q hpq
      simp only at hpq
      have := Nat.eq_of_mul_eq_mul_right hD (Nat.add_left_cancel hpq)
      exact this
    · rintro _ ⟨j, rfl⟩
      exact hl j
