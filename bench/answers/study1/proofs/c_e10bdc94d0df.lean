import FormalConjectures.ErdosProblems.«966»
import Mathlib.Combinatorics.HalesJewett

namespace Submission

def box (k : ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | n+1 => {x | ∃ a < k, ∃ t ∈ box k n, x = a + (k*k+1)*t}

private theorem split_digits {B i j a b : ℕ} (hi : i < B) (hj : j < B)
    (he : i+B*a = j+B*b) : i = j ∧ a = b := by
  have hne (m n : ℕ) (hmn : m < n) : B*m+B ≤ B*n := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      Nat.mul_le_mul_left B (show m+1 ≤ n by omega)
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · have := hne a b h
      omega
    · exact h
    · have := hne b a h
      omega
  subst b
  exact ⟨by omega, rfl⟩

theorem box_endpoints (k n : ℕ) {x y z : ℕ}
    (hx : x ∈ box k n) (hy : y ∈ box k n) (hz : z ∈ box k n)
    (h : k*y+x = k*x+z) : x = z := by
  induction n generalizing x y z with
  | zero =>
    have h1 : x = 0 := hx
    have h2 : z = 0 := hz
    omega
  | succ n ih =>
    obtain ⟨a, ha, u, hu, rfl⟩ := hx
    obtain ⟨b, hb, v, hv, rfl⟩ := hy
    obtain ⟨c, hc, w, hw, rfl⟩ := hz
    let B := k*k+1
    have hbnd (i j : ℕ) (hi : i < k) (hj : j < k) : k*i+j < B := by
      have ht := Nat.mul_le_mul_left k (show i+1 ≤ k by omega)
      simp only [Nat.mul_add, Nat.mul_one] at ht
      dsimp [B]
      omega
    have e : k*b+a + B*(k*v+u) = k*a+c + B*(k*u+w) := calc
      _ = k*(b+B*v)+(a+B*u) := by ring
      _ = k*(a+B*u)+(c+B*w) := h
      _ = _ := by ring
    obtain ⟨ed, eqhi⟩ := split_digits (hbnd b a hb ha) (hbnd a c ha hc) e
    have e' : a+k*b = c+k*a := by omega
    have hac := (split_digits ha hc e').1
    have huw := ih hu hv hw eqhi
    rw [hac, huw]

theorem box_avoids (k n a d : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ¬ (∀ j < k+1, a+j*d ∈ box k n) := by
  intro h
  have hx : a ∈ box k n := by simpa using h 0 (by omega)
  have hy : a+d ∈ box k n := by simpa using h 1 (by omega)
  have hz := h k (by omega)
  have he := box_endpoints k n hx hy hz (by ring)
  have hp := Nat.mul_pos hk hd
  omega

theorem free_of_no_steps {A : Set ℕ} {k : ℕ}
    (avoid : ∀ a d : ℕ, 0 < d → ¬ ∀ j < k+1, a+j*d ∈ A) :
    A.IsAPOfLengthFree (k+1) := by
  unfold Set.IsAPOfLengthFree
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  have hterm (j : ℕ) (hj : j < k+1) : a+j*d ∈ t := by
    rw [heq]
    refine ⟨j, ?_, ?_⟩
    · exact_mod_cast hj
    · simp [nsmul_eq_mul]
  by_cases hd : d = 0
  · subst d
    have hs : t = {a} := by
      ext x
      constructor
      · intro hx
        rw [heq] at hx
        obtain ⟨j, _, h⟩ := hx
        simpa using h.symm
      · rintro rfl
        simpa using hterm 0 (Nat.succ_pos k)
    rw [← hcard, hs]
    simp
  · exact (avoid a d (Nat.pos_of_ne_zero hd) (fun j hj => ht (hterm j hj))).elim

theorem box_free (k n : ℕ) (hk : 2 ≤ k) :
    (box k n).IsAPOfLengthFree (k+1) :=
  free_of_no_steps (fun a d hd => box_avoids k n a d hd (by omega))

theorem digits_mem_box (k n : ℕ) (u : Fin n → Fin k) :
    (∑ i, (u i : ℕ) * (k*k+1)^(i : ℕ)) ∈ box k n := by
  induction n with
  | zero => simp [box]
  | succ n ih =>
    refine ⟨(u 0 : ℕ), (u 0).isLt, _, ih (fun i => u i.succ), ?_⟩
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem encoded_mem_box {ι : Type*} [Fintype ι] (k n : ℕ) (e : ι ≃ Fin n) (u : ι → Fin k) :
    (∑ i, (u i : ℕ) * (k*k+1)^(e i : ℕ)) ∈ box k n := by
  have hm := digits_mem_box k n (fun j => u (e.symm j))
  rw [← e.sum_comp (fun j => (u (e.symm j) : ℕ) * (k*k+1)^(j : ℕ))] at hm
  simpa only [Equiv.symm_apply_apply] using hm

def F {ι : Type*} [Fintype ι] {k n : ℕ} (e : ι ≃ Fin n) (u : ι → Fin k) : ℕ :=
  ∑ i, (u i : ℕ) * (k*k+1) ^ (e i : ℕ)

theorem line_to_ap {ι : Type*} [Fintype ι] {k n : ℕ} (e : ι ≃ Fin n)
    (l : Combinatorics.Line (Fin k) ι) :
    ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin k, F e (l t) = a + (t : ℕ)*d := by
  classical
  obtain ⟨f, hf⟩ := l
  let w (i : ι) := (k*k+1) ^ (e i : ℕ)
  let c (i : ι) : ℕ := ((f i).map Fin.val).getD 0 * w i
  let v (i : ι) : ℕ := if f i = none then w i else 0
  refine ⟨∑ i, c i, ∑ i, v i, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hf
    have hp : 0 < v j := by
      have hw : 0 < w j := pow_pos (Nat.succ_pos _) _
      simpa [v, hj] using hw
    exact hp.trans_le (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => Nat.zero_le (v i)) (Finset.mem_univ j))
  · intro t
    unfold F
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change ((f i).getD t : ℕ) * w i = c i + (t : ℕ)*v i
    cases h : f i <;> simp [h,c,v]

theorem card_range_prog {k a d : ℕ} (hd : 0 < d) :
    ENat.card (Set.range fun j : Fin k => a + j.val*d) = (k : ENat) := by
  let f : Fin k → ℕ := fun j => a + j.val*d
  have hf : Function.Injective f := by
    intro x y h
    apply Fin.ext
    change a + x.val*d = a + y.val*d at h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  calc
    ENat.card (Set.range f) = ENat.card (Fin k) :=
      ENat.card_congr (Equiv.ofInjective f hf).symm
    _ = _ := by simp

theorem mono_of_steps {A : Set ℕ} {k r a d : ℕ} (c : A → Fin r)
    (hd : 0 < d) (b : Fin r) (hm : ∀ j < k, a+j*d ∈ A)
    (hcol : ∀ j (hj : j < k), c ⟨a+j*d,hm j hj⟩ = b) :
    ContainsMonoAPofLength c k := by
  classical
  let f : Fin k → ℕ := fun j => a+j.val*d
  let T := Set.range f
  have hT : T ⊆ A := by
    rintro x ⟨j,rfl⟩
    exact hm j j.isLt
  have hC (x : ℕ) (hx : x ∈ T) (hA : x ∈ A) : c ⟨x,hA⟩ = b := by
    obtain ⟨j, rfl⟩ := hx
    exact hcol j j.isLt
  have hC' (x : A) (hx : x.val ∈ T) : c x = b := hC x hx x.property
  have hAP : T.IsAPOfLength k := by
    refine ⟨a, d, card_range_prog hd, ?_⟩
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨j.val, ?_, ?_⟩
      · exact_mod_cast j.isLt
      · simp [f, nsmul_eq_mul]
    · rintro ⟨j,hj,he⟩
      have hj' : j < k := by exact_mod_cast hj
      refine ⟨⟨j,hj'⟩, ?_⟩
      first | simpa [f,nsmul_eq_mul] using he | simpa [f,nsmul_eq_mul] using he.symm
  refine ⟨b, Subtype.val ⁻¹' T, ?_, fun x hx => hC' x hx⟩
  have he : Subtype.val '' ((Subtype.val : A → ℕ) ⁻¹' T) = T := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hT hx⟩, hx, rfl⟩
  rwa [he]

theorem box_forces (k r : ℕ) : ∃ n, ∀ c : box k n → Fin r, ContainsMonoAPofLength c k := by
  classical
  obtain ⟨ι, inst, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  letI : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, ?_⟩
  intro c
  let W (u : ι → Fin k) : box k (Fintype.card ι) := ⟨F e u, encoded_mem_box k _ e u⟩
  obtain ⟨l, b, hb⟩ := H (fun u => c (W u))
  obtain ⟨a, d, hd, he⟩ := line_to_ap e l
  have hm (j : ℕ) (hj : j < k) : a+j*d ∈ box k (Fintype.card ι) := by
    rw [← he ⟨j,hj⟩]
    exact (W _).property
  refine mono_of_steps c hd b hm ?_
  intro j hj
  have heq : (⟨a+j*d, hm j hj⟩ : box k (Fintype.card ι)) = W (l ⟨j,hj⟩) :=
    Subtype.ext (he ⟨j,hj⟩).symm
  rw [heq]
  first | exact hb ⟨j,hj⟩ | exact (hb ⟨j,hj⟩).symm

theorem box_free_target (k n : ℕ) (hk : 2 ≤ k) :
    Set.IsAPOfLengthFree (box k n) ((k : ℕ∞) + 1) := by
  simpa only [Nat.cast_add, Nat.cast_one] using box_free k n hk

section
variable (k n : ℕ) (hk : 2 ≤ k)
#check box_free k n hk
#check box_free_target k n hk
#check (type_of% @Erdos966.erdos_966)
end

end Submission

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk _
  obtain ⟨n, hn⟩ := Submission.box_forces k r
  refine ⟨Submission.box k n, ?_, hn⟩
  simpa only [Nat.cast_add, Nat.cast_one] using Submission.box_free_target k n hk
