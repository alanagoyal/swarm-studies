import FormalConjectures.ErdosProblems.«966»
/-! A digit cube for Erdős problem 966. -/
namespace Birch
def enc (B : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _+1, w => w 0 + B * enc B (fun i => w i.succ)

theorem digit_rigid (k B : ℕ) (hk : 2 ≤ k) (hB : (k+1)*(k-1) < B)
    {n : ℕ} (x y z : Fin n → ℕ)
    (hx : ∀ i, x i < k) (hy : ∀ i, y i < k) (hz : ∀ i, z i < k)
    (h : k*enc B y + enc B x = k*enc B x + enc B z) :
    enc B x = enc B z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let X := enc B (fun i : Fin n => x i.succ)
    let Y := enc B (fun i : Fin n => y i.succ)
    let Z := enc B (fun i : Fin n => z i.succ)
    change k*(y 0+B*Y)+(x 0+B*X) = k*(x 0+B*X)+(z 0+B*Z) at h
    have hh : (k*y 0+x 0)+B*(k*Y+X) = (k*x 0+z 0)+B*(k*X+Z) := by
      linear_combination h
    have bound (a b : ℕ) (ha : a < k) (hb : b < k) : k*a+b<B := by
      have hm := Nat.mul_le_mul_left k (show a ≤ k-1 by omega)
      calc
        k*a+b ≤ k*(k-1)+(k-1) := by omega
        _ = (k+1)*(k-1) := by ring
        _ < B := hB
    have lo := congrArg (fun t => t % B) hh
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound _ _ (hy 0) (hx 0)),
      Nat.mod_eq_of_lt (bound _ _ (hx 0) (hz 0))] at lo
    have hlo := congrArg (fun t => t % k) lo
    simp [Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hz 0)] at hlo
    have ht : k*Y+X = k*X+Z := by
      have hp : B*(k*Y+X) = B*(k*X+Z) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hp
    have ht' : X=Z := ih _ _ _ (fun i => hx i.succ) (fun i => hy i.succ)
      (fun i => hz i.succ) ht
    change x 0+B*X = z 0+B*Z
    rw [hlo, ht']
theorem enc_affine (B t : ℕ) {n : ℕ} (a d : Fin n → ℕ) :
    enc B (fun i => a i + t * d i) = enc B a + t * enc B d := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc, ih (fun i => a i.succ) (fun i => d i.succ)]
    ring

theorem enc_pos (B : ℕ) (hB : 0 < B) {n : ℕ} (w : Fin n → ℕ)
    (h : ∃ i, 0 < w i) : 0 < enc B w := by
  induction n with
  | zero => obtain ⟨i, _⟩ := h; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨i, hi⟩ := h
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h₀
      exact Nat.add_pos_left h₀ _
    · intro hj
      exact Nat.add_pos_right _ (Nat.mul_pos hB (ih _ ⟨j, hj⟩))
def cube (k B n : ℕ) : Set ℕ :=
  Set.range (fun w : Fin n → Fin k => enc B (fun i => (w i).val))

theorem cube_missing (k B n : ℕ) (hk : 2 ≤ k) (hB : (k+1)*(k-1)<B) (a d : ℕ)
    (hd : 0<d) : ∃ i ≤ k, a+i*d ∉ cube k B n := by
  by_contra! h
  obtain ⟨x,hx⟩ := h 0 (Nat.zero_le k)
  obtain ⟨y,hy⟩ := h 1 (by omega)
  obtain ⟨z,hz⟩ := h k le_rfl
  simp only [Nat.zero_mul, Nat.add_zero] at hx
  simp only [Nat.one_mul] at hy
  change enc B (fun i => (z i).val) = a + k*d at hz
  have eq := digit_rigid k B hk hB (fun i => (x i).val) (fun i => (y i).val)
    (fun i => (z i).val) (fun i => (x i).isLt) (fun i => (y i).isLt)
    (fun i => (z i).isLt) (by rw [hx, hy, hz]; ring)
  rw [hx, hz] at eq
  have hp := Nat.mul_pos (by omega : 0<k) hd
  omega
theorem free_of_missing {k : ℕ} (hk : 2≤k) {A : Set ℕ} 
    (h : ∀ a d : ℕ, 0<d → ∃ i ≤ k, a+i*d ∉ A) : A.IsAPOfLengthFree (k+1) := by
  intro s hs hsap
  obtain ⟨a,d,hcard,hset⟩ := hsap
  by_cases hd : d=0
  · subst d
    have heq : s = {a} := by
      rw [hset]
      ext x
      constructor
      · rintro ⟨i, _, hi⟩
        simpa using hi.symm
      · intro hx
        have he : x = a := hx
        exact ⟨0, by exact_mod_cast (show 0 < k+1 by omega), by simpa using he.symm⟩
    rw [heq] at hcard
    simpa using hcard.ge
  · obtain ⟨i, hi, hm⟩ := h a d (by omega)
    exfalso
    apply hm
    apply hs
    rw [hset]
    exact ⟨i, by exact_mod_cast (show i<k+1 by omega), by simp [nsmul_eq_mul]⟩

theorem mono_of_affine {k r : ℕ} {A : Set ℕ} (C : A → Fin r) (f : Fin k → A)
    (a d : ℕ) (hd : 0<d) (hf : ∀ i, (f i).val = a+i.val*d) (c : Fin r)
    (hc : ∀ i, C (f i)=c) : ContainsMonoAPofLength C k := by
  classical
  refine ⟨c, Set.range f, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [← Set.range_comp]
    have hin : Function.Injective (Subtype.val ∘ f) := by
      intro i j he
      change (f i).val = (f j).val at he
      rw [hf, hf] at he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he))
    simpa using (ENat.card_congr (Equiv.ofInjective _ hin)).symm
  · ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simpa [nsmul_eq_mul] using (hf i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := by exact_mod_cast hi
      refine ⟨f ⟨i,hik⟩, ⟨_,rfl⟩, ?_⟩
      simpa [nsmul_eq_mul] using hf ⟨i,hik⟩
  · rintro _ ⟨i,rfl⟩
    exact hc i

end Birch

open Birch
theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  classical
  intro k r hk _
  obtain ⟨ι, inst, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  letI := inst
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let B := (k+1)*(k-1)+1
  have hB : (k+1)*(k-1)<B := Nat.lt_succ_self _
  have hBp : 0<B := Nat.zero_lt_succ _
  refine ⟨cube k B n, free_of_missing hk (cube_missing k B n hk hB), ?_⟩
  intro C
  let F (w : ι → Fin k) : cube k B n :=
    ⟨enc B (fun i => (w (e.symm i)).val), ⟨(fun i => w (e.symm i)),rfl⟩⟩
  obtain ⟨l,c,hc⟩ := hj (fun w => C (F w))
  let u (i : Fin n) := ((l.idxFun (e.symm i)).map Fin.val).getD 0
  let v (i : Fin n) : ℕ := if (l.idxFun (e.symm i)).isNone then 1 else 0
  have hd : 0<enc B v := by
    obtain ⟨i,hi⟩ := l.proper
    exact enc_pos B hBp v ⟨e i, by simp [v,hi]⟩
  refine mono_of_affine C (fun t => F (l t)) (enc B u) (enc B v) hd ?_ c hc
  intro t
  change enc B (fun i => ((l t) (e.symm i)).val) = _
  rw [← enc_affine]
  congr 1
  funext i
  change ((l.idxFun (e.symm i)).getD t).val = _
  cases he : l.idxFun (e.symm i) <;> simp [u,v,he]
