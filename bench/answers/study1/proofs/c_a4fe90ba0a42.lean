import FormalConjectures.ErdosProblems.«966»
import Mathlib.Combinatorics.HalesJewett

/-! A finite Hales–Jewett cube in the natural numbers. -/

namespace Cube966

def enc (b : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + b * enc b n (fun i => f i.succ)

theorem affine (b t : ℕ) (n : ℕ) (f g : Fin n → ℕ) :
    enc b n (fun i => f i + t * g i) = enc b n f + t * enc b n g := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    simp only [enc, ih]
    ring

theorem digits {b n : ℕ} (hb : 0 < b) (f g : Fin n → ℕ)
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (h : enc b n f = enc b n g) : f = g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    change f 0 + b * _ = g 0 + b * _ at h
    have h0 := congrArg (fun x => x % b) h
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h0
    have htail : enc b n (fun i => f i.succ) = enc b n (fun i => g i.succ) := by
      simpa [h0, Nat.ne_of_gt hb] using h
    have he := ih _ _ (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    exact Fin.cases h0 (fun j => congrFun he j) i

def word (p n : ℕ) (w : Fin n → Fin (p+1)) : ℕ :=
  enc ((p+1)^2) n (fun i => (w i).val)

theorem rigid {p n : ℕ} (u v w : Fin n → Fin (p+1))
    (h : word p n u + p * word p n v = word p n w + p * word p n w) :
    u = v := by
  let b := (p+1)^2
  have bd (a c : Fin (p+1)) : a.val + p*c.val < b := by
    have h₁ : a.val ≤ p := Nat.le_of_lt_succ a.isLt
    have h₂ : c.val ≤ p := Nat.le_of_lt_succ c.isLt
    have h₃ := Nat.mul_le_mul_left p h₂
    dsimp [b]
    nlinarith
  have he : (fun i => (u i).val + p*(v i).val) =
      (fun i => (w i).val + p*(w i).val) := by
    apply digits (b := b) (by dsimp [b]; positivity)
    · exact fun i => bd _ _
    · exact fun i => bd _ _
    · simpa only [affine, word, b] using h
  funext i
  apply Fin.ext
  have hi := congrFun he i
  change (u i).val + p*(v i).val = (w i).val + p*(w i).val at hi
  have hh : (u i).val + (v i).val*(p+1) = (v i).val + (w i).val*(p+1) := by
    nlinarith only [hi]
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u i).isLt,
    Nat.mod_eq_of_lt (v i).isLt] using congrArg (fun x => x % (p+1)) hh

theorem enc_pos {b : ℕ} (hb : 0 < b) (n : ℕ) (f : Fin n → ℕ)
    (i : Fin n) (hi : 0 < f i) : 0 < enc b n f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun j => 0 < f j → 0 < enc b (n+1) f) ?_ ?_ i hi
    · intro h
      simp only [enc]
      omega
    · intro j h
      have ht := Nat.mul_pos hb (ih (fun a => f a.succ) j h)
      simp only [enc]
      omega

theorem line_affine {ι : Type} {p n : ℕ} (e : Fin n ≃ ι)
    (l : Combinatorics.Line (Fin (p+1)) ι) :
    ∃ a d : ℕ, 0 < d ∧ ∀ t : Fin (p+1),
      word p n (fun i => l t (e i)) = a + t.val*d := by
  classical
  let b := (p+1)^2
  let f : Fin n → ℕ := fun i => ((l.idxFun (e i)).map Fin.val).getD 0
  let g : Fin n → ℕ := fun i => if l.idxFun (e i) = none then 1 else 0
  refine ⟨enc b n f, enc b n g, ?_, ?_⟩
  · obtain ⟨j,h⟩ := l.proper
    apply enc_pos (b := b) (by dsimp [b]; positivity) _ _ (e.symm j)
    simp [g, h]
  · intro t
    unfold word
    change enc b n _ = _
    rw [← affine]
    congr 1
    funext i
    cases hh : l.idxFun (e i) with
    | none => simp [hh, f, g]
    | some v => simp [hh, f, g]

theorem free (p n : ℕ) :
    (Set.range (word p n)).IsAPOfLengthFree (↑(p+2) : ℕ∞) := by
  intro s hs hap
  obtain ⟨a,d,h⟩ := hap
  have member (j : ℕ) (hj : j < p+2) : a+j*d ∈ s := by
    rw [h.eq]
    exact ⟨j, ENat.natCast_lt_natCast.mpr hj, by simp⟩
  obtain ⟨u,hu⟩ := hs (member (p+1) (by omega))
  obtain ⟨v,hv⟩ := hs (member 0 (by omega))
  obtain ⟨w,hw⟩ := hs (member 1 (by omega))
  simp only [zero_mul, add_zero] at hv
  simp only [one_mul] at hw
  have he := rigid u v w (by rw [hu,hv,hw]; ring)
  have hd : d = 0 := by
    rw [he,hv] at hu
    have : (p+1)*d = 0 := by omega
    simpa using this
  subst d
  have hs' : s = {a} := by
    ext x
    rw [h.eq]
    change (∃ j : ℕ, ∃ _ : (j : ℕ∞) < ↑(p+2), a + j • (0:ℕ) = x) ↔ x = a
    constructor
    · rintro ⟨j,_,hj⟩
      simpa [eq_comm] using hj
    · rintro rfl
      exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega), by simp⟩
  rw [← h.card, hs']
  simp

theorem progression {k a d : ℕ} (hd : 0 < d) (f : Fin k → ℕ)
    (hf : ∀ i, f i = a+i.val*d) : (Set.range f).IsAPOfLength (↑k) := by
  have inj : Function.Injective f := by
    intro i j h
    rw [hf i,hf j] at h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  refine ⟨a,d,?_,?_⟩
  · rw [← ENat.card_congr (Equiv.ofInjective f inj)]
    simp
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp [hf]⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,ENat.natCast_lt_natCast.mp hj⟩, by simp [hf]⟩

end Cube966

open Cube966 in
theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  classical
  intro k r hk hr
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨ι, hι, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (p+1)) (Fin r)
  letI := Fintype.ofFinite ι
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let A := Set.range (word p n)
  refine ⟨A, ?_, ?_⟩
  · convert free p n using 1 <;> push_cast <;> rfl
  · intro C
    let emb (w : ι → Fin (p+1)) : A := ⟨word p n (fun i => w (e i)), ⟨_,rfl⟩⟩
    obtain ⟨l,c,hc⟩ := hj (fun w => C (emb w))
    obtain ⟨a,d,hd,hl⟩ := line_affine e l
    let pts (t : Fin (p+1)) : A := emb (l t)
    refine ⟨c, Set.range pts, ?_, ?_⟩
    · rw [← Set.range_comp]
      exact progression hd _ hl
    · rintro _ ⟨t,rfl⟩
      exact hc t
