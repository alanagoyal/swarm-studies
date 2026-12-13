import FormalConjectures.ErdosProblems.«966»
/-! A digit embedding for the Hales-Jewett cube. -/
namespace Submission
open Combinatorics

private theorem pack {ι : Type} (B : ℕ) (hb : 0 < B) (s : Finset ι) :
    ∃ f : (ι → ℕ) → ℕ,
      (∀ (x y : ι → ℕ) (m : ℕ), f (fun i => x i + m * y i) = f x + m * f y) ∧
      (∀ x y, (∀ i, x i < B) → (∀ i, y i < B) → f x = f y →
        ∀ i ∈ s, x i = y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intros; simp
    · simp
  | @insert a s _ ih =>
    obtain ⟨g, hg, hinj⟩ := ih
    refine ⟨fun x => x a + B * g x, ?_, ?_⟩
    · intro x y m
      dsimp only
      rw [hg]
      ring
    · intro x y hx hy h i hi
      change x a + B * g x = y a + B * g y at h
      have ha := congrArg (fun n => n % B) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hx a), Nat.mod_eq_of_lt (hy a)] at ha
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · rw [ha] at h
        exact hinj x y hx hy (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)) i hi

private theorem endpoints {ι : Type} {k : ℕ} 
    {f : (ι → ℕ) → ℕ}
    (hf : ∀ (x y : ι → ℕ) (m : ℕ), f (fun i => x i + m * y i) = f x + m * f y)
    (hinj : ∀ x y, (∀ i, x i < k+k*k) → (∀ i, y i < k+k*k) → f x = f y →
      ∀ i, x i = y i)
    (x y z : ι → Fin k)
    (h : f (fun i => (x i).val) + k * f (fun i => (y i).val) =
      f (fun i => (z i).val) + k * f (fun i => (x i).val)) : x = z := by
  have small (u v : ι → Fin k) (i : ι) : (u i).val + k * (v i).val < k + k*k :=
    Nat.add_lt_add_of_lt_of_le (u i).isLt (Nat.mul_le_mul_left k (v i).isLt.le)
  rw [← hf, ← hf] at h
  funext i
  have hi := congrArg (fun n => n % k) (hinj _ _ (small x y) (small z x) h i)
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (x i).isLt, Nat.mod_eq_of_lt (z i).isLt] at hi
  exact Fin.ext hi

private theorem ap_of_line {k : ℕ} (u : Fin k → ℕ) (hu : Function.Injective u)
    (a d : ℕ) (he : ∀ j : Fin k, u j = a + j.val * d) :
    (Set.range u).IsAPOfLength k := by
  refine ⟨a, d, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective u hu).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · ext n
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j.val, by exact_mod_cast j.isLt, ?_⟩
      rw [he, smul_eq_mul]
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨m, by exact_mod_cast hm⟩, ?_⟩
      rw [he, smul_eq_mul]

private theorem mono {ι : Type} {k r : ℕ} {f : (ι → ℕ) → ℕ}
    (hf : ∀ (x y : ι → ℕ) (m : ℕ), f (fun i => x i + m * y i) = f x + m * f y)
    (e : (ι → Fin k) → ℕ) (he : ∀ x, e x = f (fun i => (x i).val))
    (hi : Function.Injective e)
    (hj : ∀ C : (ι → Fin k) → Fin r, ∃ l, Line.IsMono C l)
    (coloring : Set.range e → Fin r) : ContainsMonoAPofLength coloring k := by
  let E : (ι → Fin k) → Set.range e := fun w => ⟨e w, w, rfl⟩
  obtain ⟨l, c, hl⟩ := hj (fun w => coloring (E w))
  refine ⟨c, Set.range (fun j => E (l j)), ?_, ?_⟩
  · let x : ι → ℕ := fun i => match l.idxFun i with
      | none => 0
      | some t => t.val
    let y : ι → ℕ := fun i => match l.idxFun i with
      | none => 1
      | some _ => 0
    have him : (fun z : Set.range e => z.val) '' Set.range (fun j => E (l j)) =
        Set.range (fun j => e (l j)) := by
      ext n
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨E (l j), ⟨j, rfl⟩, rfl⟩
    rw [him]
    refine ap_of_line _ ?_ (f x) (f y) ?_
    · intro j t h
      obtain ⟨i, hnone⟩ := l.proper
      have hh := congrFun (hi h) i
      simpa [Line.toFun, hnone] using hh
    · intro j
      rw [he, ← hf]
      congr 1
      funext i
      cases h : l.idxFun i <;> simp [Line.toFun, x, y, h]
  · rintro _ ⟨j, rfl⟩
    exact hl j

private theorem free {ι : Type} {k : ℕ} (hk : 2 ≤ k)
    (e : (ι → Fin k) → ℕ)
    (hend : ∀ x y z, e x + k * e y = e z + k * e x → x = z) :
    (Set.range e).IsAPOfLengthFree (k + 1) := by
  intro t ht htAP
  obtain ⟨a, d, hc, he⟩ := htAP
  have mem (n : ℕ) (hn : n ≤ k) : a + n * d ∈ Set.range e := by
    apply ht
    rw [he]
    exact ⟨n, by exact_mod_cast Nat.lt_succ_of_le hn, by rw [smul_eq_mul]⟩
  obtain ⟨x, hx⟩ := mem 0 (by omega)
  obtain ⟨y, hy⟩ := mem 1 (by omega)
  obtain ⟨z, hz⟩ := mem k le_rfl
  have hxz : x = z := by
    apply hend x y z
    rw [hx, hy, hz]
    ring
  rw [← hxz, hx, zero_mul, add_zero] at hz
  have hd : d = 0 := by
    have hkd : k * d = 0 := by omega
    exact (Nat.mul_eq_zero.mp hkd).resolve_left (by omega)
  have htone : t = {a} := by
    rw [he]
    ext b
    constructor
    · rintro ⟨n, _, hn⟩
      simpa [hd] using hn.symm
    · intro ha
      exact ⟨0, by exact_mod_cast Nat.zero_lt_succ k, by simpa using (Set.mem_singleton_iff.mp ha).symm⟩
  rw [← hc]
  change t.encard ≤ 1
  rw [htone, Set.encard_singleton]

theorem result : type_of% @Erdos966.erdos_966 := by
  classical
  intro k r hk _hr
  obtain ⟨ι, hι, hj⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let _ : Fintype ι := hι
  obtain ⟨f, hf, hinj⟩ := pack (k + k*k) (by omega) (Finset.univ : Finset ι)
  have hsep : ∀ x y, (∀ i, x i < k+k*k) → (∀ i, y i < k+k*k) → f x = f y →
      ∀ i, x i = y i :=
    fun x y hx hy eq i => hinj x y hx hy eq i (Finset.mem_univ i)
  let e : (ι → Fin k) → ℕ := fun w => f (fun i => (w i).val)
  have hi : Function.Injective e := by
    intro x y h
    have hs (w : ι → Fin k) (i : ι) : (w i).val < k+k*k :=
      lt_of_lt_of_le (w i).isLt (Nat.le_add_right _ _)
    funext i
    exact Fin.ext (hsep _ _ (hs x) (hs y) h i)
  refine ⟨Set.range e, free hk e (endpoints hf hsep), mono hf e (fun _ => rfl) hi hj⟩

end Submission
