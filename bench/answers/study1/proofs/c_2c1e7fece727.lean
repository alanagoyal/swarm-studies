import FormalConjectures.ErdosProblems.«1090»

/-! A finite planar realization of the monochromatic lines in the Hales–Jewett theorem. -/

namespace Birch1090

def digits (B : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + B * digits B n (fun i => f (i+1))

theorem digits_zero {B : ℤ} (hB : 0 < B) (n : ℕ) (f : ℕ → ℤ)
    (hb : ∀ i < n, -B < f i ∧ f i < B)
    (he : digits B n f = 0) : ∀ i < n, f i = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    let g := fun i => f (i+1)
    let r := digits B n g
    change f 0 + B*r = 0 at he
    have hb0 := hb 0 (Nat.zero_lt_succ n)
    have hr : r = 0 := by
      rcases lt_trichotomy r 0 with hn | hz | hp
      · have hh : r ≤ -1 := by omega
        nlinarith [mul_nonneg (le_of_lt hB) (show 0 ≤ -1-r by omega)]
      · exact hz
      · have hh : 1 ≤ r := by omega
        nlinarith [mul_nonneg (le_of_lt hB) (show 0 ≤ r-1 by omega)]
    rw [hr, mul_zero, add_zero] at he
    intro i hi
    cases i with
    | zero => exact he
    | succ i => exact ih g (fun j hj => hb (j+1) (by omega)) hr i (by omega)

theorem digits_linear (B a b : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    digits B n (fun i => a*f i + b*g i) = a*digits B n f + b*digits B n g := by
  induction n generalizing f g with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem decode_line {B m h : ℤ} (hB : 0 < B) (n : ℕ) (v d : ℕ → ℤ)
    (bounded : ∀ i < n, -B < m*v i - h*d i ∧ m*v i - h*d i < B)
    (det : m * digits B n v = h * digits B n d) :
    ∀ i < n, m*v i = h*d i := by
  have hz : digits B n (fun i => m*v i + (-h)*d i) = 0 := by
    rw [digits_linear]
    linarith
  intro i hi
  have hc := digits_zero hB n _ (by simpa [sub_eq_add_neg, neg_mul] using bounded) hz i hi
  linarith

end Birch1090

namespace Birch1090

theorem height_bounds (n : ℕ) (K : ℤ) (f : ℕ → ℤ)
    (hb : ∀ i < n, 0 ≤ f i ∧ f i ≤ K) :
    0 ≤ digits 1 n f ∧ digits 1 n f ≤ (n:ℤ)*K := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    have hf := hb 0 (Nat.zero_lt_succ _)
    have ht := ih (fun i => f (i+1)) (fun i hi => hb (i+1) (by omega))
    simp only [digits, one_mul, Nat.cast_succ]
    constructor <;> nlinarith

theorem digit_le_height (n : ℕ) (f : ℕ → ℤ) (h : ∀ i < n, 0 ≤ f i ∧ f i ≤ 1)
    (j : ℕ) (hj : j < n) : f j ≤ digits 1 n f := by
  induction n generalizing j f with
  | zero => omega
  | succ n ih =>
    simp only [digits, one_mul]
    have ht := fun (i : ℕ) (hi : i < n) => h (i+1) (by omega)
    cases j with
    | zero =>
      exact le_add_of_nonneg_right (height_bounds n 1 (fun i => f (i+1)) ht).1
    | succ j =>
      exact le_trans (ih (fun i => f (i+1)) ht j (by omega))
        (le_add_of_nonneg_left (h 0 (by omega)).1)

theorem full_word_line (n : ℕ) (K : ℤ) (hK : 0 ≤ K) (w u d : ℕ → ℤ)
    (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ K) (hu : ∀ i < n, 0 ≤ u i ∧ u i ≤ K)
    (hd : ∀ i < n, d i = 0 ∨ (d i = 1 ∧ u i = 0))
    (hj : ∃ j < n, d j = 1)
    (B : ℤ) (hB : 2*(n:ℤ)*K < B)
    (det : digits 1 n d * (digits B n w - digits B n u) =
         (digits 1 n w - digits 1 n u) * digits B n d) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ K ∧ ∀ i < n, w i = u i + t*d i := by
  let m := digits 1 n d
  let h := digits 1 n w - digits 1 n u
  have h01 : ∀ i < n, 0 ≤ d i ∧ d i ≤ 1 := by
    intro i hi
    rcases hd i hi with hz | ⟨ho,-⟩
    · rw [hz]; decide
    · rw [ho]; decide
  obtain ⟨j, hj, hdj⟩ := hj
  have hm := height_bounds n 1 d h01
  change 0 ≤ m ∧ m ≤ (n:ℤ)*1 at hm
  have hmp := digit_le_height n d h01 j hj
  change d j ≤ m at hmp
  rw [hdj] at hmp
  have hh : -((n:ℤ)*K) ≤ h ∧ h ≤ (n:ℤ)*K := by
    dsimp [h]
    have h₁ := height_bounds n K w hw
    have h₂ := height_bounds n K u hu
    constructor <;> linarith
  have henc : digits B n (fun i => w i - u i) = digits B n w - digits B n u := by
    simpa [sub_eq_add_neg] using digits_linear B 1 (-1) n w u
  have hcoeff := decode_line (B := B) (m := m) (h := h)
    (by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℤ)) hK]) n
    (fun i => w i - u i) d (by
      intro i hi
      have hwi := hw i hi
      have hui := hu i hi
      have h₁ := mul_nonneg hm.1 (show 0 ≤ K - (w i - u i) by omega)
      have h₂ := mul_nonneg hm.1 (show 0 ≤ (w i - u i) + K by omega)
      have h₃ := mul_nonneg (show 0 ≤ (n:ℤ) - m by omega) hK
      rcases hd i hi with hz | ⟨ho,-⟩
      · rw [hz, mul_zero, sub_zero]
        constructor <;> nlinarith
      · rw [ho, mul_one]
        constructor <;> nlinarith) (by rw [henc]; exact det)
  have huj : u j = 0 := by rcases hd j hj with hz | ⟨-, huj⟩ <;> omega
  have hjc := hcoeff j hj
  rw [huj, sub_zero, hdj, mul_one] at hjc
  refine ⟨w j, (hw j hj).1, (hw j hj).2, ?_⟩
  intro i hi
  have hi' := hcoeff i hi
  rw [← hjc] at hi'
  have he : m * (w i - u i - w j * d i) = 0 := by
    calc
      _ = m*(w i-u i) - (m*w j)*d i := by ring
      _ = 0 := sub_eq_zero.mpr hi'
  rcases mul_eq_zero.mp he with hzero | hzero <;> omega

end Birch1090
namespace Birch1090
open Finset
abbrev Word (n k : ℕ) := Fin n → Fin k

def extDigit {n : ℕ} (f : Fin n → ℤ) (i : ℕ) : ℤ :=
  if hi : i < n then f ⟨i, hi⟩ else 0

def wordDigit {n k : ℕ} (w : Word n k) := extDigit (fun i => ((w i).val : ℤ))

noncomputable def pt (B : ℤ) (n : ℕ) (f : ℕ → ℤ) : Fin 2 → ℝ :=
  ![(digits B n f : ℝ), (digits 1 n f : ℝ)]

def eval {n k : ℕ} (p : Fin n → Option (Fin k)) (t : Fin k) : Word n k :=
  fun i => (p i).getD t

def HJ (k : ℕ) := ∃ n : ℕ, ∀ C : Word n k → Fin 2,
  ∃ p : Fin n → Option (Fin k), (∃ j, p j = none) ∧
    ∃ c, ∀ t, C (eval p t) = c

theorem pt_inj {n k : ℕ} (B : ℤ) (hB : (k:ℤ) < B) :
    Function.Injective (fun w : Word n k => pt B n (wordDigit w)) := by
  intro w z he
  have hx := congrFun he 0
  change ((digits B n (wordDigit w) : ℤ) : ℝ) = (digits B n (wordDigit z) : ℝ) at hx
  have hx' : digits B n (wordDigit w) = digits B n (wordDigit z) := by exact_mod_cast hx
  have hz : digits B n (fun i => 1 * wordDigit w i + (-1) * wordDigit z i) = 0 := by
    rw [digits_linear, hx']; ring
  have h := digits_zero (show 0 < B by omega) n _ (by
    intro i hi
    simp [wordDigit, extDigit, hi]
    have hw := (w ⟨i,hi⟩).isLt
    have hv := (z ⟨i,hi⟩).isLt
    omega) hz
  funext i
  apply Fin.ext
  have hh := h i.val i.isLt
  simp [wordDigit, extDigit, i.isLt] at hh
  omega

noncomputable def carrier (a v : Fin 2 → ℝ) : AffineSubspace ℝ (Fin 2 → ℝ) :=
  { carrier := {x | ∃ t : ℝ, x = t • v + a}
    smul_vsub_vadd_mem' := by
      rintro r _ _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ ⟨t,rfl⟩
      refine ⟨r*(p-q)+t, ?_⟩
      ext i
      change r * ((p*v i+a i)-(q*v i+a i))+(t*v i+a i) = (r*(p-q)+t)*v i+a i
      ring }

theorem from_HJ {k : ℕ} (hk : 3 ≤ k) (hj : HJ k) :
    ∃ (A : Finset (Fin 2 → ℝ)), ∀ (C : A → Fin 2),
      ∃ (S : Finset (Fin 2 → ℝ)), ∃ (hSA : S ⊆ A),
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card ≥ k ∧
          (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
          ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  classical
  obtain ⟨n, hj⟩ := hj
  let B : ℤ := 2*(n:ℤ)*(k:ℤ) + k + 1
  let F : Word n k → (Fin 2 → ℝ) := fun w => pt B n (wordDigit w)
  have hiF : Function.Injective F := pt_inj B (by
    change (k:ℤ) < 2*(n:ℤ)*(k:ℤ) + k + 1
    nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℤ)) (Nat.cast_nonneg k : 0 ≤ (k:ℤ))])
  let A := univ.image F
  have ha (w : Word n k) : F w ∈ A := mem_image_of_mem _ (mem_univ _)
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨p, ⟨j, hj⟩, c, hc⟩ := hj (fun w => C ⟨F w, ha w⟩)
  let S := univ.image (fun t => F (eval p t))
  have memS (t : Fin k) : F (eval p t) ∈ S := mem_image_of_mem _ (mem_univ _)
  have hSA : S ⊆ A := by
    rintro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.mp hx
    apply ha
  let zero : Fin k := ⟨0,by omega⟩
  let u := wordDigit (eval p zero)
  let d := extDigit (fun i => if p i = none then (1:ℤ) else 0)
  let a := pt B n u
  let v := pt B n d
  let L := carrier a v
  have formula (t : Fin k) : wordDigit (eval p t) = fun i => (1:ℤ)*u i + t.val*d i := by
    funext i
    by_cases hi : i < n
    · cases he : p ⟨i,hi⟩ with
      | none => simp [wordDigit, extDigit, hi, u, d, eval, he, zero]
      | some s => simp [wordDigit, extDigit, hi, u, d, eval, he]
    · simp [wordDigit, extDigit, hi, u, d]
  have param (t : Fin k) : F (eval p t) = (t.val:ℝ) • v + a := by
    ext i
    fin_cases i
    · change (digits B n (wordDigit (eval p t)) : ℝ) =
        (t.val : ℝ) * (digits B n d : ℝ) + (digits B n u : ℝ)
      rw [formula, digits_linear]
      push_cast
      ring
    · change (digits 1 n (wordDigit (eval p t)) : ℝ) =
        (t.val : ℝ) * (digits 1 n d : ℝ) + (digits 1 n u : ℝ)
      rw [formula, digits_linear]
      push_cast
      ring
  have contain : (S : Set (Fin 2 → ℝ)) ⊆ L := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.mp hx
    exact ⟨_, param t⟩
  have haz : F (eval p zero) = a := rfl
  refine ⟨S, hSA, ?_, ?_, ?_, ?_⟩
  · apply (collinear_iff_of_mem (show a ∈ (S : Set (Fin 2 → ℝ)) from haz ▸ memS zero)).mpr
    exact ⟨v, fun _ h => contain h⟩
  · have inj : Function.Injective (fun t => F (eval p t)) := by
      intro s t h
      simpa [eval, hj] using congrFun (hiF h) j
    simp [S, card_image_of_injective _ inj]
  · intro y hy hspan
    obtain ⟨w, -, rfl⟩ := mem_image.mp hy
    obtain ⟨r, hr⟩ := (show affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤ L from affineSpan_le.mpr contain) hspan
    have hx := congrFun hr 0
    have hy := congrFun hr 1
    change (digits B n (wordDigit w) : ℝ) = r * (digits B n d : ℝ) + (digits B n u : ℝ) at hx
    change (digits 1 n (wordDigit w) : ℝ) = r * (digits 1 n d : ℝ) + (digits 1 n u : ℝ) at hy
    have det : (digits 1 n d : ℝ) * ((digits B n (wordDigit w) : ℝ) - (digits B n u : ℝ)) =
        ((digits 1 n (wordDigit w) : ℝ) - (digits 1 n u : ℝ)) * (digits B n d : ℝ) := by
      rw [hx, hy]; ring
    have bounds (z : Word n k) (i : ℕ) (hi : i < n) :
        0 ≤ wordDigit z i ∧ wordDigit z i ≤ (k:ℤ) := by
      simp [wordDigit, extDigit, hi, Nat.le_of_lt (z ⟨i,hi⟩).isLt]
    obtain ⟨t, _, _, ht⟩ := full_word_line n k (by positivity) (wordDigit w) u d
      (bounds w) (bounds _) (by
        intro i hi
        cases he : p ⟨i,hi⟩ <;> simp [d, u, wordDigit, extDigit, hi, eval, he, zero])
      ⟨j.val,j.isLt,by simp [d, extDigit, j.isLt, hj]⟩ B
      (by dsimp [B]; omega) (by exact_mod_cast det)
    have htj := ht j.val j.isLt
    simp [wordDigit, d, u, extDigit, j.isLt, eval, zero, hj] at htj
    have hw : w = eval p (w j) := by
      funext i
      have hh := ht i.val i.isLt
      cases he : p i with
      | none =>
        simp [wordDigit, d, u, extDigit, i.isLt, eval, zero, he] at hh
        simp [eval, he]
        apply Fin.ext
        omega
      | some s =>
        simp [wordDigit, d, u, extDigit, i.isLt, eval, zero, he] at hh
        apply Fin.ext
        simpa [eval, he] using hh
    rw [hw]
    exact memS _
  · refine ⟨c, ?_⟩
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.mp hx
    exact hc t
end Birch1090

namespace Birch1090

theorem hj_fin (k : ℕ) : HJ k := by
  classical
  obtain ⟨ι, hι, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, ?_⟩
  intro C
  obtain ⟨l, c, h⟩ := H (fun w => C (fun i => w (e.symm i)))
  refine ⟨fun i => l.idxFun (e.symm i), ?_, c, ?_⟩
  · obtain ⟨j,hj⟩ := l.proper
    exact ⟨e j, by simpa using hj⟩
  · intro t
    exact h t

end Birch1090

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  exact Birch1090.from_HJ hk (Birch1090.hj_fin k)
