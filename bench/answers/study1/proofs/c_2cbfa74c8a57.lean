import FormalConjectures.ErdosProblems.«1090»
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic

/-! # Finite word configurations in the real plane -/
namespace MapleGrid

/-- Uniqueness of zero for a bounded signed base expansion. -/
theorem signed_digits {B : ℤ} (hB : 0 < B) :
    ∀ {n : ℕ} (c : Fin n → ℤ), (∀ i, |c i| < B) →
      (∑ i, c i * B ^ i.val) = 0 → ∀ i, c i = 0 := by
  intro n
  induction n with
  | zero => intro c hc hs i; exact Fin.elim0 i
  | succ n ih =>
    intro c hc hs
    let t := ∑ i : Fin n, c i.succ * B ^ i.val
    have eqn : c 0 + t * B = 0 := by
      rw [Fin.sum_univ_succ] at hs
      simpa [t, Finset.sum_mul, pow_succ, mul_assoc, Fin.val_succ] using hs
    have hz : c 0 = 0 := by
      have hd : B ∣ c 0 := ⟨-t, by linarith [eqn, mul_comm t B]⟩
      by_contra hn
      have hle := Int.le_of_dvd (abs_pos.mpr hn) (show B ∣ |c 0| by simpa using hd)
      exact (not_le.mpr (hc 0)) hle
    have ht : t = 0 := by
      rw [hz, zero_add] at eqn
      exact (mul_eq_zero.mp eqn).resolve_right (ne_of_gt hB)
    exact Fin.cases hz (ih (fun i => c i.succ) (fun i => hc i.succ) ht)

abbrev Plane := Fin 2 → ℝ

def paramLine (p v : Plane) : AffineSubspace ℝ Plane where
  carrier := {q | ∃ t : ℝ, q = t • v + p}
  smul_vsub_vadd_mem' := by
    intro r a b c ha hb hc
    rcases ha with ⟨s,rfl⟩
    rcases hb with ⟨t,rfl⟩
    rcases hc with ⟨u,rfl⟩
    refine ⟨r * (s - t) + u, ?_⟩
    ext i
    change r * ((s * v i + p i) - (t * v i + p i)) + (u * v i + p i) =
      (r * (s - t) + u) * v i + p i
    ring


abbrev Word (n k : ℕ) := Fin n → Fin k
abbrev Pat (n k : ℕ) := Fin n → Option (Fin k)
variable {n k : ℕ}
def fill (p : Pat n k) (a : Fin k) : Word n k := fun i => (p i).getD a
def digits (w : Word n k) : Fin n → ℤ := fun i => (w i).val
def base (p : Pat n k) : Fin n → ℤ := fun i => ((p i).map (fun a => (a.val : ℤ))).getD 0
def dir (p : Pat n k) : Fin n → ℤ := fun i => if (p i).isNone then 1 else 0
def X (f : Fin n → ℤ) := ∑ i, f i
def Y (B : ℤ) (f : Fin n → ℤ) := ∑ i, f i * B ^ i.val
def pt (B : ℤ) (f : Fin n → ℤ) : Plane := ![(X f : ℝ), (Y B f : ℝ)]
def coef (w : Word n k) (p : Pat n k) (i : Fin n) : ℤ :=
  X (dir p) * (digits w i - base p i) - (X (digits w) - X (base p)) * dir p i

theorem chooseBase (n k : ℕ) : ∃ B : ℤ, 0 < B ∧
    ∀ (w : Word n k) (p : Pat n k) i, |coef w p i| < B := by
  classical
  let f (a : Word n k × Pat n k × Fin n) := |coef a.1 a.2.1 a.2.2|
  obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨max b 0 + 1, by omega, ?_⟩
  intro w p i
  have h : |coef w p i| ≤ b := hb (Set.mem_range_self (w,p,i))
  omega

theorem dir_pos (p : Pat n k) {j : Fin n} (hj : p j = none) : 0 < X (dir p) := by
  classical
  have h : dir p j ≤ ∑ i, dir p i :=
    Finset.single_le_sum (fun i _ => by dsimp [dir]; split <;> decide) (Finset.mem_univ j)
  have h1 : (1 : ℤ) ≤ X (dir p) := by simpa [dir,hj,X] using h
  omega

theorem fill_pt (B : ℤ) (p : Pat n k) (a : Fin k) :
    pt B (digits (fill p a)) = (a.val : ℝ) • pt B (dir p) + pt B (base p) := by
  have h (i : Fin n) : digits (fill p a) i = (a.val : ℤ) * dir p i + base p i := by
    cases e : p i <;> simp [digits,fill,dir,base,e]
  have hx : X (digits (fill p a)) = (a.val : ℤ) * X (dir p) + X (base p) := by
    simp [X, Finset.mul_sum, Finset.sum_add_distrib, h]
  have hy : Y B (digits (fill p a)) = (a.val : ℤ) * Y B (dir p) + Y B (base p) := by
    simp [Y, Finset.mul_sum, Finset.sum_add_distrib, h, add_mul, mul_assoc]
  ext i
  fin_cases i
  · change (X (digits (fill p a)) : ℝ) = (a.val : ℝ) * (X (dir p) : ℝ) + (X (base p) : ℝ)
    exact_mod_cast hx
  · change (Y B (digits (fill p a)) : ℝ) = (a.val : ℝ) * (Y B (dir p) : ℝ) + (Y B (base p) : ℝ)
    exact_mod_cast hy

theorem zero_coef {B : ℤ} (hB : 0 < B) (w : Word n k) (p : Pat n k)
    (hb : ∀ i, |coef w p i| < B)
    {t : ℝ} (ht : pt B (digits w) = t • pt B (dir p) + pt B (base p)) :
    ∀ i, coef w p i = 0 := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  change (X (digits w) : ℝ) = t * (X (dir p) : ℝ) + (X (base p) : ℝ) at h0
  change (Y B (digits w) : ℝ) = t * (Y B (dir p) : ℝ) + (Y B (base p) : ℝ) at h1
  have eqR : (X (dir p) : ℝ) * ((Y B (digits w) : ℝ) - (Y B (base p) : ℝ)) -
      ((X (digits w) : ℝ) - (X (base p) : ℝ)) * (Y B (dir p) : ℝ) = 0 := by
    rw [h0,h1]; ring
  have eqZ : X (dir p) * (Y B (digits w) - Y B (base p)) -
      (X (digits w) - X (base p)) * Y B (dir p) = 0 := by exact_mod_cast eqR
  apply signed_digits hB _ hb
  simpa only [coef,Y,sub_mul,mul_sub,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum] using eqZ

theorem recover (w : Word n k) (p : Pat n k) {j : Fin n} (hj : p j = none)
    (hz : ∀ i, coef w p i = 0) : w = fill p (w j) := by
  have hm := dir_pos p hj
  have hJ := hz j
  have hdj : dir p j = 1 := by simp [dir,hj]
  have hbj : base p j = 0 := by simp [base,hj]
  simp only [coef,hdj,hbj,sub_zero,mul_one] at hJ
  funext i
  apply Fin.ext
  have hi := hz i
  cases e : p i with
  | none =>
    have hdi : dir p i = 1 := by simp [dir,e]
    have hbi : base p i = 0 := by simp [base,e]
    simp only [coef,hdi,hbi,sub_zero,mul_one] at hi
    change (w i).val = ((p i).getD (w j)).val
    rw [e]
    change (w i).val = (w j).val
    have hh : digits w i = digits w j := by
      apply mul_left_cancel₀ (ne_of_gt hm)
      linarith
    unfold digits at hh
    exact_mod_cast hh
  | some a =>
    have hdi : dir p i = 0 := by simp [dir,e]
    have hbi : base p i = (a.val : ℤ) := by simp [base,e]
    simp only [coef,hdi,hbi,mul_zero,sub_zero] at hi
    change (w i).val = ((p i).getD (w j)).val
    rw [e]
    change (w i).val = a.val
    have hh : digits w i = (a.val : ℤ) := by
      rcases mul_eq_zero.mp hi with h | h
      · omega
      · omega
    unfold digits at hh
    exact_mod_cast hh

def RamseyWords (n k : ℕ) : Prop :=
  ∀ f : Word n k → Fin 2, ∃ p : Pat n k, (∃ j, p j = none) ∧
    ∃ c, ∀ a, f (fill p a) = c

theorem realize (h : RamseyWords n k) :
    ∃ A : Finset Plane, ∀ C : A → Fin 2, ∃ S : Finset Plane, ∃ hSA : S ⊆ A,
      Collinear ℝ (S : Set Plane) ∧ S.card ≥ k ∧
      (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set Plane) → y ∈ S) ∧
      ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  classical
  obtain ⟨B,hB,hb⟩ := chooseBase n k
  let P (w : Word n k) := pt B (digits w)
  let A := Finset.univ.image P
  have memA w : P w ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨p,⟨j,hj⟩,c,hc⟩ := h (fun w => C ⟨P w,memA w⟩)
  let Q (a : Fin k) := P (fill p a)
  let S := Finset.univ.image Q
  have hSA : S ⊆ A := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact memA _
  have hsub : (S : Set Plane) ⊆ (paramLine (pt B (base p)) (pt B (dir p)) : Set Plane) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    exact ⟨(a.val : ℝ),fill_pt B p a⟩
  have hcol : Collinear ℝ (S : Set Plane) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    exact ⟨_,_,fun q hq => hsub hq⟩
  refine ⟨S,hSA,hcol,?_,?_,c,?_⟩
  · have inj : Function.Injective Q := by
      intro a b hab
      change pt B (digits (fill p a)) = pt B (digits (fill p b)) at hab
      rw [fill_pt,fill_pt] at hab
      have h0 := congrFun hab 0
      change (a.val : ℝ) * (X (dir p) : ℝ) + (X (base p) : ℝ) =
        (b.val : ℝ) * (X (dir p) : ℝ) + (X (base p) : ℝ) at h0
      have hm : (0 : ℝ) < (X (dir p) : ℝ) := by exact_mod_cast dir_pos p hj
      have he := mul_right_cancel₀ (ne_of_gt hm) (add_right_cancel h0)
      apply Fin.ext
      exact_mod_cast he
    simp [S,Finset.card_image_of_injective _ inj]
  · intro y hy hsp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    have H := affineSpan_le.mpr hsub
    obtain ⟨t,ht⟩ := H hsp
    have hw := recover w p hj (zero_coef hB w p (hb w p) ht)
    exact Finset.mem_image.mpr ⟨w j,Finset.mem_univ _,congrArg P hw.symm⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc a

theorem ramseyWords_exists (k : ℕ) : ∃ n, RamseyWords n k := by
  classical
  obtain ⟨ι,inst,hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  letI := inst
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n,?_⟩
  intro f
  obtain ⟨l,c,hc⟩ := hι (fun w => f (fun i => w (e.symm i)))
  obtain ⟨j,hj⟩ := l.proper
  refine ⟨fun i => l.idxFun (e.symm i), ⟨e j,by simpa using hj⟩,c,?_⟩
  intro a
  exact hc a

end MapleGrid

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k _
  obtain ⟨n,hn⟩ := MapleGrid.ramseyWords_exists k
  exact MapleGrid.realize hn
