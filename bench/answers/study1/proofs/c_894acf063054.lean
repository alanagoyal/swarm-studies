import FormalConjectures.ErdosProblems.«966»
/-! A Hales–Jewett digit cube for Erdős problem 966. -/
namespace Submission
private def enc {ι : Type*} (B : ℕ) (f : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i :: l => f i + B * enc B f l

private theorem enc_add {ι : Type*} (B : ℕ) (f g : ι → ℕ) (l : List ι) :
    enc B (fun i => f i + g i) l = enc B f l + enc B g l := by
  induction l with
  | nil => simp [enc]
  | cons i l ih => simp only [enc, ih]; ring

private theorem enc_mul {ι : Type*} (B a : ℕ) (f : ι → ℕ) (l : List ι) :
    enc B (fun i => a * f i) l = a * enc B f l := by
  induction l with
  | nil => simp [enc]
  | cons i l ih => simp only [enc, ih]; ring

private theorem enc_inj {ι : Type*} {B : ℕ} (hB : 0 < B)
    {f g : ι → ℕ} (hf : ∀ i, f i < B) (hg : ∀ i, g i < B)
    (l : List ι) (h : enc B f l = enc B g l) :
    ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    change f j + B * enc B f l = g j + B * enc B g l at h
    have eqj := congrArg (· % B) h
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hf j), Nat.mod_eq_of_lt (hg j)] at eqj
    have et : enc B f l = enc B g l := by
      rw [eqj] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    intro i hi
    rcases List.mem_cons.mp hi with e | e
    · simpa [e] using eqj
    · exact ih et i e

private theorem endpoints {ι : Type*} {k : ℕ} (hk : 2 ≤ k)
    (l : List ι) (u v w : ι → Fin k)
    (h : k * enc (k*k+1) (fun i => (v i).val) l =
      (k-1) * enc (k*k+1) (fun i => (u i).val) l + enc (k*k+1) (fun i => (w i).val) l) :
    enc (k*k+1) (fun i => (u i).val) l = enc (k*k+1) (fun i => (w i).val) l := by
  let B := k*k+1
  have hk' : k - 1 + 1 = k := by omega
  have hlt (a b : Fin k) : (k-1)*a.val + b.val < B := by
    dsimp [B]
    have ha := Nat.mul_le_mul_left (k-1) (Nat.le_of_lt a.isLt)
    have hb := b.isLt
    have he := congrArg (· * k) hk'
    simp only [Nat.add_mul, one_mul] at he
    omega
  have he := enc_inj (B := B) (by dsimp [B]; omega)
    (f := fun i => k * (v i).val) (g := fun i => (k-1)*(u i).val + (w i).val)
    (fun i => by dsimp [B]; have := Nat.mul_le_mul_left k (Nat.le_of_lt (v i).isLt); omega)
    (fun i => hlt _ _) l (by rw [enc_add, enc_mul, enc_mul]; exact h)
  have hw (i) (hi : i ∈ l) : (u i).val = (w i).val := by
    have e := he i hi
    have ea := congrArg (· * (u i).val) hk'
    simp only [Nat.add_mul, one_mul] at ea
    have hmod : (k * (v i).val + (u i).val) % k =
        (k * (u i).val + (w i).val) % k := congrArg (· % k) (by omega)
    simpa [Nat.add_mod, Nat.mod_eq_of_lt (u i).isLt, Nat.mod_eq_of_lt (w i).isLt] using hmod
  clear he h
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [enc]
    rw [hw j (by simp), ih (fun i hi => hw i (by simp [hi]))]
private def cube {ι : Type*} (k : ℕ) (l : List ι) : Set ℕ :=
  Set.range (fun u : ι → Fin k => enc (k*k+1) (fun i => (u i).val) l)

private theorem no_large {ι : Type*} {k : ℕ} (hk : 2 ≤ k) (l : List ι)
    {a d : ℕ} (hd : 0 < d) (hm : ∀ j ≤ k, a+j*d ∈ cube k l) : False := by
  obtain ⟨u,hu⟩ := hm 0 (by omega)
  obtain ⟨v,hv⟩ := hm 1 (by omega)
  obtain ⟨w,hw⟩ := hm k le_rfl
  change enc _ _ _ = _ at hu hv hw
  simp only [Nat.zero_mul, Nat.add_zero] at hu
  simp only [Nat.one_mul] at hv
  have hka : (k-1)*a + a = k*a := by
    rw [← Nat.succ_mul]; congr 1; omega
  have eq := endpoints hk l u v w (by rw [hu,hv,hw,Nat.mul_add]; omega)
  rw [hu,hw] at eq
  have := Nat.mul_pos (show 0 < k by omega) hd
  omega

private theorem digits_linear {ι : Type*} (B : ℕ) (l : List ι)
    (f a d : ι → ℕ) (t : ℕ) (h : ∀ i, f i = a i + t*d i) :
    enc B f l = enc B a l + t * enc B d l := by
  rw [show f = (fun i => a i + t * d i) from funext h, enc_add, enc_mul]

private theorem digits_pos {ι : Type*} {B : ℕ} (hB : 0 < B) (l : List ι) (f : ι → ℕ)
    (h : ∃ i ∈ l, 0 < f i) : 0 < enc B f l := by
  induction l with
  | nil => simpa using h
  | cons j l ih =>
    obtain ⟨i,hi,hi'⟩ := h
    rcases List.mem_cons.mp hi with e | e
    · subst i; simp only [enc]; omega
    · have := Nat.mul_pos hB (ih ⟨i,e,hi'⟩)
      simp only [enc]; omega

theorem word_line (k r : ℕ) (hk : 2 ≤ k) : ∃ A : Set ℕ,
    (∀ a d : ℕ, 0 < d → (∀ j ≤ k, a+j*d ∈ A) → False) ∧
    ∀ C : A → Fin r, ∃ c a d, 0 < d ∧
      ∀ t : Fin k, ∃ x : A, x.val = a+t.val*d ∧ C x = c := by
  classical
  obtain ⟨ι, inst, h⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  letI := Fintype.ofFinite ι
  let l := (Finset.univ : Finset ι).toList
  have mem (i : ι) : i ∈ l := by simp [l]
  refine ⟨cube k l, fun a d hd hm => no_large hk l hd hm, ?_⟩
  intro C
  let word (u : ι → Fin k) : cube k l :=
    ⟨enc (k*k+1) (fun i => (u i).val) l, ⟨u,rfl⟩⟩
  obtain ⟨q, c, hc⟩ := h (fun u => C (word u))
  let base (i : ι) := ((q.idxFun i).map Fin.val).getD 0
  let step (i : ι) := if q.idxFun i = none then 1 else 0
  refine ⟨c, enc (k*k+1) base l, enc (k*k+1) step l, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := q.proper
    apply digits_pos (by omega) l step
    exact ⟨i, mem i, by simp [step, hi]⟩
  · intro t
    refine ⟨word (q t), ?_, hc t⟩
    apply digits_linear
    intro i
    cases hi : q.idxFun i with
    | none => simp [base, step, hi, Combinatorics.Line.apply_def]
    | some b => simp [base, step, hi, Combinatorics.Line.apply_def]

private theorem wrap {k r : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (free : ∀ a d : ℕ, 0 < d → (∀ j ≤ k, a+j*d ∈ A) → False)
    (mono : ∀ C : A → Fin r, ∃ c a d, 0 < d ∧
      ∀ t : Fin k, ∃ x : A, x.val = a+t.val*d ∧ C x = c) :
    A.IsAPOfLengthFree ((k : ℕ∞)+1) ∧ ∀ C : A → Fin r, ContainsMonoAPofLength C k := by
  classical
  constructor
  · intro s hs hap
    obtain ⟨a, d, hcard, hset⟩ := hap
    by_cases hd : d = 0
    · subst d
      have hpos : (0 : ℕ∞) < ↑k + 1 := by exact_mod_cast (show 0 < k+1 by omega)
      have hs' : s = {a} := by
        rw [hset]
        ext x
        simp only [nsmul_zero, add_zero, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, e⟩; exact e.symm
        · intro e; exact ⟨0, hpos, e.symm⟩
      rw [hs'] at hcard
      rw [← hcard]
      simp
    · exfalso
      apply free a d (Nat.pos_of_ne_zero hd)
      intro j hj
      apply hs
      rw [hset]
      exact ⟨j, by exact_mod_cast (show j < k+1 by omega), by simp⟩
  · intro C
    obtain ⟨c, a, d, hd, ht⟩ := mono C
    choose x hx hc using ht
    let f (t : Fin k) := a+t.val*d
    have hf : Function.Injective f := by
      intro i j e
      change a+i.val*d = a+j.val*d at e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e))
    have him : Subtype.val '' Set.range x = Set.range f := by
      ext z
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, (hx t).symm⟩
      · rintro ⟨t,rfl⟩
        exact ⟨x t, ⟨t,rfl⟩, hx t⟩
    refine ⟨c, Set.range x, ?_, ?_⟩
    · rw [him]
      refine ⟨a,d,?_,?_⟩
      · rw [ENat.card_congr (Equiv.ofInjective f hf).symm]
        simp
      · ext z
        constructor
        · rintro ⟨t,rfl⟩
          exact ⟨t.val, ENat.coe_lt_coe.mpr t.isLt, by simp [f]⟩
        · rintro ⟨j,hj,rfl⟩
          exact ⟨⟨j, ENat.coe_lt_coe.mp hj⟩, by simp [f]⟩
    · rintro _ ⟨t,rfl⟩
      exact hc t

theorem result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨A, hA, hC⟩ := word_line k r hk
  exact ⟨A, wrap hk hA hC⟩

end Submission
