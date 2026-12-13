import FormalConjectures.ErdosProblems.«966»

namespace Submission

theorem digits_unique (B : ℕ) : ∀ (n : ℕ) (f g : Fin n → ℕ), (∀ i, f i < B) → (∀ i, g i < B) →
    ∑ i, f i * B ^ (i : ℕ) = ∑ i, g i * B ^ (i : ℕ) → f = g := by
  intro n
  induction n with
  | zero => intro f g _ _ _; funext i; exact i.elim0
  | succ n ih =>
    intro f g hf hg h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    have e1 : ∀ φ : Fin (n+1) → ℕ, ∑ i : Fin n, φ i.succ * B ^ ((i.succ : Fin (n+1)) : ℕ) = B * ∑ i : Fin n, φ i.succ * B ^ (i : ℕ) := by
      intro φ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Fin.val_succ, pow_succ]; ring
    rw [e1 f, e1 g] at h
    simp only [Fin.val_zero, pow_zero, mul_one] at h
    have h0 : f 0 = g 0 := by
      have := congrArg (· % B) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at this
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have hrest : ∑ i : Fin n, f i.succ * B ^ (i : ℕ) = ∑ i : Fin n, g i.succ * B ^ (i : ℕ) := by
      rw [h0] at h
      have := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hB this
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _) hrest
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

def enc (k n : ℕ) (w : Fin n → Fin k) : ℕ := ∑ j, (w j : ℕ) * (k*k+1) ^ (j : ℕ)

theorem three_term (k n : ℕ) (x y z : Fin n → Fin k)
    (h : k * enc k n y + enc k n x = k * enc k n x + enc k n z) : x = z := by
  have key := digits_unique (k*k+1) n (fun j => k * y j + x j) (fun j => k * x j + z j) ?_ ?_ ?_
  · funext j
    have h1 := congrFun key j
    have h2 := congrArg (· % k) h1
    simp only [Nat.mul_add_mod] at h2
    rw [Nat.mod_eq_of_lt (x j).isLt, Nat.mod_eq_of_lt (z j).isLt] at h2
    exact Fin.ext h2
  · intro j; have := (x j).isLt; have := (y j).isLt; nlinarith
  · intro j; have := (x j).isLt; have := (z j).isLt; nlinarith
  · unfold enc at h
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    exact h

end Submission

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨ι, _, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  have hk0 : 0 < k := by omega
  refine ⟨Set.range (Submission.enc k n), ?_, ?_⟩
  · intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, hset⟩ := hAP
    have mem : ∀ m : ℕ, m ≤ k → a + m * d ∈ t := by
      intro m hm
      rw [hset]
      refine ⟨m, ?_, by simp⟩
      have : m < k + 1 := by omega
      exact_mod_cast this
    obtain ⟨x, hx⟩ := ht (mem 0 (Nat.zero_le _))
    obtain ⟨y, hy⟩ := ht (mem 1 (by omega))
    obtain ⟨z, hz⟩ := ht (mem k le_rfl)
    have hxz := Submission.three_term k n x y z (by rw [hx, hy, hz]; ring)
    subst hxz
    have hd : d = 0 := by
      have h2 : a + 0 * d = a + k * d := by rw [← hx, hz]
      have h3 : k * d = 0 := by omega
      rcases Nat.mul_eq_zero.mp h3 with h4 | h4
      · omega
      · exact h4
    subst hd
    have ht1 : t = {a} := by
      rw [hset]; ext w; simp only [smul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, h⟩; exact h.symm
      · intro h; exact ⟨0, by exact_mod_cast (show (0:ℕ) < k + 1 by omega), h.symm⟩
    rw [ht1] at hcard
    simp at hcard
    have : ((k + 1 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) := by push_cast; exact hcard.symm
    have := Nat.cast_injective this
    omega
  · intro coloring
    have lin : ∀ l : Combinatorics.Line (Fin k) ι, ∀ x : Fin k,
        Submission.enc k n (l x ∘ e.symm) = Submission.enc k n (l ⟨0, hk0⟩ ∘ e.symm) + (x : ℕ) *
          ∑ j : Fin n, (if l.idxFun (e.symm j) = none then 1 else 0) * (k*k+1) ^ (j : ℕ) := by
      intro l x
      simp only [Submission.enc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Function.comp, Combinatorics.Line.apply_def]
      cases h : l.idxFun (e.symm j) <;> simp
    have pos : ∀ l : Combinatorics.Line (Fin k) ι, 0 < ∑ j : Fin n, (if l.idxFun (e.symm j) = none then 1 else 0) * (k*k+1) ^ (j : ℕ) := by
      intro l
      obtain ⟨i, hi⟩ := l.proper
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ (e i)))
      simp [hi]
    let C : (ι → Fin k) → Fin r := fun v => coloring ⟨Submission.enc k n (v ∘ e.symm), ⟨_, rfl⟩⟩
    obtain ⟨l, c, hl⟩ := hHJ C
    set a := Submission.enc k n (l ⟨0, hk0⟩ ∘ e.symm) with ha
    set d := ∑ j : Fin n, (if l.idxFun (e.symm j) = none then 1 else 0) * (k*k+1) ^ (j : ℕ) with hd
    have hdpos : 0 < d := pos l
    let g : Fin k → Set.range (Submission.enc k n) := fun x => ⟨Submission.enc k n (l x ∘ e.symm), ⟨_, rfl⟩⟩
    refine ⟨c, Set.range g, ?_, ?_⟩
    · have himg : (fun x : Set.range (Submission.enc k n) => (x : ℕ)) '' Set.range g
          = Set.range (fun x : Fin k => a + (x : ℕ) * d) := by
        rw [← Set.range_comp]
        congr 1
        funext x
        exact lin l x
      rw [himg]
      have hinj : Function.Injective (fun x : Fin k => a + (x : ℕ) * d) := by
        intro x y hxy
        simp only at hxy
        have := Nat.eq_of_mul_eq_mul_right hdpos (Nat.add_left_cancel hxy)
        exact Fin.ext this
      refine ⟨a, d, ?_, ?_⟩
      · rw [← ENat.card_congr (Equiv.ofInjective _ hinj), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      · ext w
        simp only [Set.mem_range, Set.mem_setOf_eq, smul_eq_mul]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨x, by exact_mod_cast x.isLt, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨⟨m, by exact_mod_cast hm⟩, rfl⟩
    · rintro m ⟨x, rfl⟩
      exact hl x
