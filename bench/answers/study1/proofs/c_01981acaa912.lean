import FormalConjectures.ErdosProblems.«966»
import Mathlib.Combinatorics.HalesJewett

/-!
# Proof of Erdős Problem 966

For all `k, r ≥ 2`, there exists a finite set `A ⊆ ℕ` containing no non-trivial arithmetic
progression of length `k + 1` such that every `r`-coloring of `A` contains a monochromatic
non-trivial arithmetic progression of length `k`.

We encode the Hales–Jewett cube `{0, ..., k - 1}^N` in base `2k`. Since `2(k - 1) < 2k`,
addition of two elements and multiplication by `2` are carry-free, so any `(k + 1)`-AP in `A`
must be a `(k + 1)`-AP in each base-`2k` digit (which lies in `{0, ..., k - 1}`) and is
therefore constant. On the other hand, any monochromatic combinatorial line in the cube
(guaranteed by `Combinatorics.Line.exists_mono_in_high_dimension`) maps to a monochromatic
non-trivial `k`-AP in `A`.
-/

namespace Submission

private lemma base_repr_inj {B N : ℕ} (hB : 0 < B) {f g : Fin N → ℕ}
    (hf : ∀ i, f i < B) (hg : ∀ i, g i < B)
    (heq : ∑ i : Fin N, f i * B ^ i.val = ∑ i : Fin N, g i * B ^ i.val) :
    f = g := by
  induction N with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ N ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hmul_f : ∑ x : Fin N, f x.succ * (B * B ^ x.val) =
        B * ∑ x : Fin N, f x.succ * B ^ x.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hmul_g : ∑ x : Fin N, g x.succ * (B * B ^ x.val) =
        B * ∑ x : Fin N, g x.succ * B ^ x.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hmul_f, hmul_g] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
      exact hmod
    have hrest : ∑ x : Fin N, f x.succ * B ^ x.val = ∑ x : Fin N, g x.succ * B ^ x.val := by
      rw [h0] at heq
      exact Nat.mul_left_cancel hB (Nat.add_left_cancel heq)
    have htail := ih (fun i => hf i.succ) (fun i => hg i.succ) hrest
    funext i
    exact Fin.cases h0 (fun j => congrFun htail j) i

private lemma int_ap_const {k : ℕ} (hk : 2 ≤ k) (u : Fin (k + 1) → ℤ)
    (hlo : ∀ n, 0 ≤ u n) (hhi : ∀ n, u n < k)
    (hmid : ∀ n (hn : n + 2 ≤ k),
      u ⟨n, by omega⟩ + u ⟨n + 2, by omega⟩ = 2 * u ⟨n + 1, by omega⟩) :
    u ⟨1, by omega⟩ = u ⟨0, by omega⟩ := by
  have hlin : ∀ m (hm : m ≤ k),
      u ⟨m, by omega⟩ = u ⟨0, by omega⟩ + (m : ℤ) * (u ⟨1, by omega⟩ - u ⟨0, by omega⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      match m with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        have h1 := ih n (by omega) (by omega)
        have h2 := ih (n + 1) (by omega) (by omega)
        have h3 := hmid n hm
        push_cast at h2 ⊢
        linarith
  have hk_eq := hlin k le_rfl
  have h0_lo := hlo ⟨0, by omega⟩
  have h0_hi := hhi ⟨0, by omega⟩
  have hk_lo := hlo ⟨k, by omega⟩
  have hk_hi := hhi ⟨k, by omega⟩
  set δ := u ⟨1, by omega⟩ - u ⟨0, by omega⟩
  have hδ0 : δ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : δ ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ δ := by omega
      nlinarith
  linarith

private def encode (k N : ℕ) (x : Fin N → Fin k) : ℕ :=
  ∑ i : Fin N, (x i).val * (2 * k) ^ i.val

private lemma encode_range_ap_free {k N : ℕ} (hk : 2 ≤ k) :
    (Set.range (encode k N)).IsAPOfLengthFree (↑k + 1) := by
  intro t ht hap
  rcases hap with ⟨a, d, hcard, hteq⟩
  exfalso
  have hd : d ≠ 0 := by
    intro hd0
    have htsing : t = {a} := by
      ext x
      rw [hteq]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hd0, smul_zero, add_zero]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by norm_cast; omega, rfl⟩
    rw [htsing] at hcard
    have h1 : ENat.card ↑({a} : Set ℕ) = 1 := by simp
    rw [h1] at hcard
    have hlt : (1 : ℕ∞) < (k : ℕ∞) + 1 := by norm_cast; omega
    exact hlt.ne hcard
  have hmem : ∀ n : Fin (k + 1), a + n.val * d ∈ Set.range (encode k N) := by
    intro n
    apply ht
    rw [hteq]
    refine ⟨n.val, ?_, by simp⟩
    norm_cast
    omega
  choose x hx using hmem
  have hmid : ∀ n (hn : n + 2 ≤ k) (i : Fin N),
      (x ⟨n, by omega⟩ i).val + (x ⟨n + 2, by omega⟩ i).val =
        2 * (x ⟨n + 1, by omega⟩ i).val := by
    intro n hn
    have hsum : encode k N (x ⟨n, by omega⟩) + encode k N (x ⟨n + 2, by omega⟩) =
        2 * encode k N (x ⟨n + 1, by omega⟩) := by
      rw [hx ⟨n, by omega⟩, hx ⟨n + 2, by omega⟩, hx ⟨n + 1, by omega⟩]
      ring
    simp only [encode, ← Finset.sum_add_distrib, Finset.mul_sum] at hsum
    have hlhs : ∑ i : Fin N,
        ((x ⟨n, by omega⟩ i).val * (2 * k) ^ i.val +
          (x ⟨n + 2, by omega⟩ i).val * (2 * k) ^ i.val) =
        ∑ i : Fin N,
          ((x ⟨n, by omega⟩ i).val + (x ⟨n + 2, by omega⟩ i).val) * (2 * k) ^ i.val :=
      Finset.sum_congr rfl fun i _ => by ring
    have hrhs : ∑ i : Fin N, 2 * ((x ⟨n + 1, by omega⟩ i).val * (2 * k) ^ i.val) =
        ∑ i : Fin N, (2 * (x ⟨n + 1, by omega⟩ i).val) * (2 * k) ^ i.val :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs] at hsum
    have heqf := base_repr_inj (by omega : 0 < 2 * k)
      (fun i => by have := (x ⟨n, by omega⟩ i).isLt; have := (x ⟨n + 2, by omega⟩ i).isLt; omega)
      (fun i => by have := (x ⟨n + 1, by omega⟩ i).isLt; omega)
      hsum
    intro i
    exact congrFun heqf i
  have hx10 : ∀ i : Fin N, (x ⟨1, by omega⟩ i).val = (x ⟨0, by omega⟩ i).val := by
    intro i
    have hint := int_ap_const hk (fun n => ((x n i).val : ℤ))
      (fun n => Int.natCast_nonneg _)
      (fun n => by exact_mod_cast (x n i).isLt)
      (fun n hn => by exact_mod_cast hmid n hn i)
    exact_mod_cast hint
  have heq10 : encode k N (x ⟨1, by omega⟩) = encode k N (x ⟨0, by omega⟩) := by
    simp only [encode, hx10]
  rw [hx ⟨1, by omega⟩, hx ⟨0, by omega⟩] at heq10
  simp only [one_mul, zero_mul, add_zero] at heq10
  omega

theorem result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨ι, hfin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let : Fintype ι := Fintype.ofFinite ι
  let N : ℕ := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  refine ⟨Set.range (encode k N), encode_range_ap_free hk, ?_⟩
  intro coloring
  let C : (ι → Fin k) → Fin r := fun y =>
    coloring ⟨encode k N (y ∘ e.symm), ⟨y ∘ e.symm, rfl⟩⟩
  obtain ⟨l, c, hl⟩ := hHJ C
  let a : ℕ := ∑ j : Fin N,
    (match l.idxFun (e.symm j) with | none => 0 | some v => v.val) * (2 * k) ^ j.val
  let d : ℕ := ∑ j : Fin N,
    (match l.idxFun (e.symm j) with | none => 1 | some _ => 0) * (2 * k) ^ j.val
  have hline_enc : ∀ t : Fin k, encode k N ((l t) ∘ e.symm) = a + t.val * d := by
    intro t
    dsimp only [encode, a, d, Function.comp_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : l.idxFun (e.symm j) with
    | none =>
      have happ : (l t) (e.symm j) = t := l.apply_none t (e.symm j) h
      rw [happ]
      ring
    | some v =>
      have happ : (l t) (e.symm j) = v := by
        change (l.idxFun (e.symm j)).getD t = v
        rw [h]
        rfl
      rw [happ]
      ring
  have hd_pos : 0 < d := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    have hle : (match l.idxFun (e.symm (e i₀)) with | none => 1 | some _ => 0) *
        (2 * k) ^ (e i₀).val ≤ d :=
      Finset.single_le_sum
        (f := fun j : Fin N =>
          (match l.idxFun (e.symm j) with | none => 1 | some _ => 0) * (2 * k) ^ j.val)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ (e i₀))
    rw [e.symm_apply_apply, hi₀] at hle
    simp only [one_mul] at hle
    exact lt_of_lt_of_le (pow_pos (by omega) _) hle
  let f : Fin k → ↑(Set.range (encode k N)) := fun t =>
    ⟨encode k N ((l t) ∘ e.symm), ⟨(l t) ∘ e.symm, rfl⟩⟩
  refine ⟨c, Set.range f, ?_, ?_⟩
  · refine ⟨a, d, ?_, ?_⟩
    · have himg : (fun x : ↑(Set.range (encode k N)) => (x : ℕ)) '' Set.range f =
          Set.range (fun t : Fin k => a + t.val * d) := by
        ext x
        simp only [Set.mem_image, Set.mem_range, f, hline_enc]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
      rw [himg]
      have hinj : Function.Injective (fun t : Fin k => a + t.val * d) := by
        intro t₁ t₂ h
        have hmul : t₁.val * d = t₂.val * d := Nat.add_left_cancel h
        have hval : t₁.val = t₂.val := Nat.eq_of_mul_eq_mul_right hd_pos hmul
        exact Fin.ext hval
      rw [← ENat.card_congr (Equiv.ofInjective _ hinj)]
      simp
    · ext x
      simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, f, hline_enc, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t.val, by exact_mod_cast t.isLt, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        have hnk : n < k := by exact_mod_cast hn
        exact ⟨_, ⟨⟨n, hnk⟩, rfl⟩, rfl⟩
  · rintro m ⟨t, rfl⟩
    exact hl t

end Submission
