import FormalConjectures.ErdosProblems.«966»
import Mathlib.Combinatorics.HalesJewett

namespace Erdos966

def cubeCode {k n : ℕ} (x : Fin n → Fin k) : ℕ :=
  ∑ i, (x i : ℕ) * (k ^ 2 + 1) ^ (i : ℕ)

private lemma uniqueCoeffs {B n : ℕ} (u v : Fin n → ℕ)
    (hu : ∀ i, u i < B) (hv : ∀ i, v i < B)
    (he : ∑ i, u i * B ^ (i : ℕ) = ∑ i, v i * B ^ (i : ℕ)) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at he
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← Nat.mul_assoc, ← Finset.sum_mul] at he
    have hh := congrArg (fun t : ℕ => t % B) he
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at hh
    have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have ht : (fun i : Fin n => u i.succ) = (fun i : Fin n => v i.succ) := by
      apply ih _ _ (fun i => hu i.succ) (fun i => hv i.succ)
      rw [hh] at he
      exact Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel he)
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

theorem cubeCode_rigid {k n : ℕ} (hk : 2 ≤ k) (x y z : Fin n → Fin k)
    (h : (k-1)*cubeCode x + cubeCode z = k*cubeCode y) : x = z := by
  let B := k^2+1
  let u (i : Fin n) := (k-1)*(x i : ℕ) + (z i : ℕ)
  let v (i : Fin n) := k*(y i : ℕ)
  have hu : ∀ i, u i < B := by
    intro i
    calc
      u i ≤ (k-1)*k + k := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_of_lt (x i).isLt)) (Nat.le_of_lt (z i).isLt)
      _ = k*k := by
        rw [← Nat.succ_mul]
        exact congrArg (fun t : ℕ => t*k) (show (k-1).succ = k by omega)
      _ < B := by simp [B, pow_two]
  have hv : ∀ i, v i < B := by
    intro i
    have h₁ := Nat.mul_le_mul_left k (Nat.le_of_lt (y i).isLt)
    exact lt_of_le_of_lt h₁ (by simp [B, pow_two])
  have he : ∑ i, u i * B ^ (i : ℕ) = ∑ i, v i * B ^ (i : ℕ) := by
    simpa only [cubeCode, Finset.mul_sum, ← Finset.sum_add_distrib, B, u, v,
      Nat.add_mul, Nat.mul_assoc] using h
  have hh := uniqueCoeffs u v hu hv he
  funext i
  apply Fin.ext
  have hcoord : (k-1)*(x i : ℕ) + (z i : ℕ) = k*(y i : ℕ) := congrFun hh i
  have hs : k-1+1 = k := by omega
  have hsum : k * (x i : ℕ) + (z i : ℕ) = k*(y i : ℕ) + (x i : ℕ) := by
    calc
      _ = ((k-1+1)*(x i : ℕ)) + (z i : ℕ) := by rw [hs]
      _ = ((k-1)*(x i : ℕ) + (z i : ℕ)) + (x i : ℕ) := by ring
      _ = _ := by rw [hcoord]
  have hm := congrArg (fun t : ℕ => t % k) hsum
  simpa [Nat.add_mod, Nat.mod_eq_of_lt (x i).isLt, Nat.mod_eq_of_lt (z i).isLt] using hm.symm

theorem cubeCode_range_free {k n : ℕ} (hk : 2 ≤ k) :
    (Set.range (@cubeCode k n)).IsAPOfLengthFree (k + 1) := by
  intro t ht ⟨a,d,hcard,hset⟩
  exfalso
  have mem (i : ℕ) (hi : i < k+1) : a + i • d ∈ t := by
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, rfl⟩
  obtain ⟨x,hx⟩ := ht (mem 0 (by omega))
  obtain ⟨y,hy⟩ := ht (mem 1 (by omega))
  obtain ⟨z,hz⟩ := ht (mem k (by omega))
  simp only [smul_eq_mul, zero_mul, one_mul, add_zero] at hx hy hz
  have hrig : (k-1)*cubeCode x + cubeCode z = k*cubeCode y := by
    rw [hx,hy,hz]
    have hs : k-1+1 = k := by omega
    calc
      _ = (k-1+1)*a + k*d := by ring
      _ = _ := by rw [hs, Nat.mul_add]
  have heq := cubeCode_rigid hk x y z hrig
  rw [← heq, hx] at hz
  have hd : d = 0 := by
    have hkd : k*d = 0 := by omega
    rcases Nat.mul_eq_zero.mp hkd with h | h <;> omega
  subst d
  have ht' : t = {a} := by
    rw [hset]
    ext b
    simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,_,h⟩
      exact h.symm
    · rintro rfl
      exact ⟨0, by exact_mod_cast (show 0 < k+1 by omega), rfl⟩
  rw [ht'] at hcard
  have hbad : (1 : ℕ) = k+1 := by exact_mod_cast (show (1 : ℕ∞) = k+1 by simpa using hcard)
  omega

theorem cubeCode_range_free_equiv {k n : ℕ} (hk : 2 ≤ k) {ι : Type*}
    [Fintype ι] (e : ι ≃ Fin n) :
    (Set.range (fun x : ι → Fin k =>
      ∑ i, (x i : ℕ) * (k^2+1) ^ (e i : ℕ))).IsAPOfLengthFree (k+1) := by
  intro t ht
  have hf := cubeCode_range_free (n := n) hk
  apply @hf t
  intro m hm
  obtain ⟨x, rfl⟩ := ht hm
  refine ⟨fun j => x (e.symm j), ?_⟩
  unfold cubeCode
  symm
  apply Fintype.sum_equiv e
  intro i
  simp

theorem cubeCode_line_affine {k n : ℕ} {ι : Type*} [Fintype ι]
    (l : Combinatorics.Line (Fin k) ι) (e : ι ≃ Fin n) :
    ∃ c D : ℕ, 0 < D ∧ ∀ t : Fin k,
      (∑ i, ((l t i : Fin k) : ℕ) * (k^2+1)^(e i : ℕ)) = c + (t : ℕ)*D := by
  classical
  let w (i : ι) := (k^2+1)^(e i : ℕ)
  let fixed (i : ι) : ℕ := match l.idxFun i with
    | some v => (v : ℕ) * w i
    | none => 0
  let moving (i : ι) : ℕ := if l.idxFun i = none then w i else 0
  refine ⟨∑ i, fixed i, ∑ i, moving i, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    have hm : 0 < moving i := by
      rw [show moving i = w i by simp [moving, hi]]
      exact pow_pos (Nat.succ_pos _) _
    exact lt_of_lt_of_le hm (Finset.single_le_sum
      (fun j _ => Nat.zero_le (moving j)) (Finset.mem_univ i))
  · intro t
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (((l.idxFun i).getD t : Fin k) : ℕ) * w i = fixed i + (t : ℕ) * moving i
    cases h : l.idxFun i <;> simp [fixed, moving, h]

end Erdos966

namespace Submission

theorem mono_of_ap {A : Set ℕ} {r k : ℕ} (c : A → Fin r) (f : Fin k → A)
    (a d : ℕ) (hd : 0 < d) (hf : ∀ i, (f i).val = a + i.val * d)
    (hk : 1 ≤ k) (hc : ∀ i, c (f i) = c (f ⟨0, hk⟩)) :
    ContainsMonoAPofLength c k := by
  let g : Fin k → ℕ := fun i => a + i.val * d
  have hinj : Function.Injective g := by
    intro i j h
    change a + i.val * d = a + j.val * d at h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have himg : (fun x : A => x.val) '' Set.range f = Set.range g := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hf i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, ⟨i, rfl⟩, hf i⟩
  refine ⟨c (f ⟨0, hk⟩), Set.range f, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [himg]
    change (Set.range g).encard = k
    calc
      (Set.range g).encard = ENat.card (Fin k) :=
        ENat.card_congr (Equiv.ofInjective g hinj).symm
      _ = k := by simp
  · rw [himg]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hc i

end Submission

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let e := Fintype.equivFin ι
  let E : (ι → Fin k) → ℕ := fun x => ∑ i, (x i : ℕ) * (k^2+1)^(e i : ℕ)
  refine ⟨Set.range E, Erdos966.cubeCode_range_free_equiv hk e, ?_⟩
  intro coloring
  obtain ⟨l, col, hl⟩ := hHJ (fun x => coloring ⟨E x, x, rfl⟩)
  obtain ⟨c, D, hD, hline⟩ := Erdos966.cubeCode_line_affine l e
  refine Submission.mono_of_ap coloring (fun t => ⟨E (l t), l t, rfl⟩) c D hD
    (fun t => hline t) (by omega) ?_
  intro i
  exact (hl i).trans (hl ⟨0, by omega⟩).symm
