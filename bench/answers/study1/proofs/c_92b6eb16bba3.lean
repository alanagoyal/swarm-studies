import FormalConjectures.ErdosProblems.«966»
namespace Birch
private def enc {I : Type*} (b : ℕ) (s : List I) (f : I → ℕ) : ℕ :=
  match s with
  | [] => 0
  | i :: tail => f i + b * enc b tail f

private theorem enc_add {I : Type*} (b : ℕ) (s : List I) (f g : I → ℕ) :
    enc b s (fun i => f i + g i) = enc b s f + enc b s g := by
  induction s with
  | nil => simp [enc]
  | cons i s ih => simp only [enc, ih]; ring

private theorem enc_mul {I : Type*} (b : ℕ) (s : List I) (c : ℕ) (f : I → ℕ) :
    enc b s (fun i => c * f i) = c * enc b s f := by
  induction s with
  | nil => simp [enc]
  | cons i s ih => simp only [enc, ih]; ring

private theorem digits_eq {I : Type*} {b : ℕ} (hb : 0 < b) (s : List I) {f g : I → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b) (h : enc b s f = enc b s g) :
    ∀ i ∈ s, f i = g i := by
  induction s with
  | nil => simp
  | cons a s ih =>
    change f a + b * enc b s f = g a + b * enc b s g at h
    have ha := congrArg (· % b) h
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf a), Nat.mod_eq_of_lt (hg a)] at ha
    rw [ha] at h
    have ht := Nat.mul_left_cancel hb (Nat.add_left_cancel h)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact ih ht i hi

private theorem endpoint_eq {I : Type*} (m : ℕ) (s : List I) (f g h : I → Fin (m+1))
    (e : (m+1) * enc ((m+1)^2+1) s (fun i => (g i).val) =
      m * enc ((m+1)^2+1) s (fun i => (f i).val) + enc ((m+1)^2+1) s (fun i => (h i).val)) :
    ∀ i ∈ s, f i = h i := by
  let b := (m+1)^2+1
  have eqn : enc b s (fun i => (m+1) * (g i).val) =
      enc b s (fun i => m * (f i).val + (h i).val) := by
    rw [enc_add, enc_mul, enc_mul]; exact e
  have H := digits_eq (b := b) (by dsimp [b]; omega) s
    (f := fun i => (m+1) * (g i).val) (g := fun i => m * (f i).val + (h i).val)
    (fun i => by have H := Nat.mul_le_mul_left (m+1) (Nat.le_of_lt (g i).isLt); dsimp [b]; nlinarith)
    (fun i => by have H := Nat.mul_le_mul_left m (Nat.le_of_lt (f i).isLt); have := (h i).isLt; dsimp [b]; nlinarith)
    eqn
  intro i hi
  specialize H i hi
  have HH : (f i).val + (m+1) * (g i).val = (h i).val + (m+1) * (f i).val := by nlinarith
  have HH' := congrArg (· % (m+1)) HH
  apply Fin.ext
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f i).isLt, Nat.mod_eq_of_lt (h i).isLt] using HH'

private theorem enc_pos {I : Type*} {b : ℕ} (hb : 0 < b) (s : List I) (f : I → ℕ)
    (i : I) (hi : i ∈ s) (hf : 0 < f i) : 0 < enc b s f := by
  induction s with
  | nil => simp at hi
  | cons a s ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · simp only [enc]; omega
    · have h' := Nat.mul_pos hb (ih h)
      simp only [enc]; omega

private def word {I : Type*} (m : ℕ) (s : List I) (f : I → Fin (m+1)) :=
  enc ((m+1)^2+1) s (fun i => (f i).val)

private theorem cube_endpoints {I : Type*} (m : ℕ) (s : List I) (hs : ∀ i, i ∈ s)
    (a d : ℕ) (h0 : a ∈ Set.range (word m s)) (h1 : a+d ∈ Set.range (word m s))
    (hk : a+(m+1)*d ∈ Set.range (word m s)) : d = 0 := by
  obtain ⟨f, hf⟩ := h0
  obtain ⟨g, hg⟩ := h1
  obtain ⟨v, hv⟩ := hk
  have H : (m+1) * word m s g = m * word m s f + word m s v := by rw [hf,hg,hv]; ring
  have heq : f = v := funext (fun i => endpoint_eq m s f g v H i (hs i))
  rw [← heq, hf] at hv
  nlinarith

private theorem line_affine {I : Type*} (m : ℕ) (s : List I) (hs : ∀ i, i ∈ s)
    (l : Combinatorics.Line (Fin (m+1)) I) :
    ∃ a d : ℕ, 0 < d ∧ ∀ x, word m s (l x) = a + x.val * d := by
  let c : I → ℕ := fun i => ((l.idxFun i).map Fin.val).getD 0
  let v : I → ℕ := fun i => if (l.idxFun i).isNone then 1 else 0
  let b := (m+1)^2+1
  refine ⟨enc b s c, enc b s v, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    apply enc_pos (by dsimp [b]; omega) s v i (hs i)
    simp [v,hi]
  · intro x
    have hv : (fun i => (l x i).val) = fun i => c i + x.val * v i := by
      funext i
      change (l.toFun x i).val = _
      cases hi : l.idxFun i <;> simp [Combinatorics.Line.toFun, c, v, hi]
    unfold word
    rw [hv,enc_add,enc_mul]

private theorem cube_free {I : Type*} (m : ℕ) (s : List I) (hs : ∀ i, i ∈ s) :
    (Set.range (word m s)).IsAPOfLengthFree (↑(m+2 : ℕ)) := by
  intro t ht hap
  obtain ⟨a, d, hc, he⟩ := hap
  have mem (i : ℕ) (hi : i < m+2) : a+i*d ∈ t := by
    rw [he]
    exact ⟨i,ENat.coe_lt_coe.mpr hi,by simp⟩
  have hd := cube_endpoints m s hs a d
    (ht (by simpa using mem 0 (by omega))) (ht (by simpa using mem 1 (by omega)))
    (ht (mem (m+1) (by omega)))
  have sub : t.Subsingleton := by
    intro x hx y hy
    rw [he] at hx hy
    obtain ⟨i, _, hi⟩ := hx
    obtain ⟨j, _, hj⟩ := hy
    simpa [hd] using (hi.symm.trans (show a+i • d = y by simpa [hd] using hj))
  rw [← hc]
  exact Set.encard_le_one_iff_subsingleton.mpr sub

private theorem ap_range (k a d : ℕ) (hd : 0 < d) :
    (Set.range (fun x : Fin k => a+x.val*d)).IsAPOfLength (↑k) := by
  let F := fun x : Fin k => a+x.val*d
  have hinj : Function.Injective F := by
    intro x y h
    have hm : x.val*d = y.val*d := Nat.add_left_cancel h
    apply Fin.ext
    exact Nat.mul_left_cancel hd (by simpa only [Nat.mul_comm d] using hm)
  refine ⟨a,d,?_,?_⟩
  · change ENat.card (Set.range F) = ↑k
    calc
      ENat.card (Set.range F) = ENat.card (Fin k) := ENat.card_congr (Equiv.ofInjective F hinj).symm
      _ = ↑k := by simp
  · ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, ENat.coe_lt_coe.mpr i.isLt, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,ENat.coe_lt_coe.mp hi⟩,by simp⟩


private def raw (m : ℕ) (u : List (Fin (m+1))) := word m u id

private theorem map_raw {I : Type*} (m : ℕ) (s : List I) (f : I → Fin (m+1)) :
    raw m (s.map f) = word m s f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (f a).val + _ * raw m (s.map f) = (f a).val + _ * word m s f
    rw [ih]

private theorem enc_pad (m : ℕ) (u : List (Fin (m+1))) (j : ℕ) :
    raw m (u ++ List.replicate j 0) = raw m u := by
  induction u with
  | nil =>
    induction j with
    | zero => rfl
    | succ j ih =>
      change 0 + ((m+1)^2+1) * raw m (List.replicate j 0) = 0
      change raw m (List.replicate j 0) = 0 at ih
      rw [ih, Nat.mul_zero]
  | cons a u ih =>
    change a.val + _ * raw m (u ++ _) = a.val + _ * raw m u
    rw [ih]

private theorem represent (m n : ℕ) (u : List (Fin (m+1))) (hu : u.length ≤ n) :
    raw m u ∈ Set.range (word m (List.finRange n)) := by
  let v := u ++ List.replicate (n-u.length) (0 : Fin (m+1))
  have hv : v.length = n := by simp [v]; omega
  have gen (t : List (Fin (m+1))) :
      raw m t ∈ Set.range (word m (List.finRange t.length)) := by
    refine ⟨t.get, ?_⟩
    rw [← map_raw]
    congr 1
    simp
  have ht := gen v
  rw [hv] at ht
  simpa [v, enc_pad] using ht

private theorem uniform_endpoints (m a d : ℕ)
    (h0 : a ∈ Set.range (raw m)) (h1 : a+d ∈ Set.range (raw m))
    (hk : a+(m+1)*d ∈ Set.range (raw m)) : d = 0 := by
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := hk
  let n := u.length + v.length + w.length
  apply cube_endpoints m (List.finRange n) (fun i => by simp) a d
  · rw [← hu]
    exact represent m n u (by dsimp [n]; omega)
  · rw [← hv]
    exact represent m n v (by dsimp [n]; omega)
  · rw [← hw]
    exact represent m n w (by dsimp [n]; omega)
private theorem uniform_free (m : ℕ) :
    (Set.range (raw m)).IsAPOfLengthFree (↑(m+2 : ℕ)) := by
  intro t ht hap
  obtain ⟨a, d, hc, he⟩ := hap
  have mem (i : ℕ) (hi : i < m+2) : a+i*d ∈ t := by
    rw [he]
    exact ⟨i,ENat.coe_lt_coe.mpr hi,by simp⟩
  have hd := uniform_endpoints m a d
    (ht (by simpa using mem 0 (by omega))) (ht (by simpa using mem 1 (by omega)))
    (ht (mem (m+1) (by omega)))
  have sub : t.Subsingleton := by
    intro x hx y hy
    rw [he] at hx hy
    obtain ⟨i, _, hi⟩ := hx
    obtain ⟨j, _, hj⟩ := hy
    simpa [hd] using (hi.symm.trans (show a+i • d = y by simpa [hd] using hj))
  rw [← hc]
  exact Set.encard_le_one_iff_subsingleton.mpr sub

end Birch

open Birch in
theorem Birch.uniform_witness (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Set ℕ, A.IsAPOfLengthFree (k+1) ∧
      ∀ r : ℕ, ∀ coloring : A → Fin r, ContainsMonoAPofLength coloring k := by
  classical
  cases k with
  | zero => omega
  | succ m =>
    let A := Set.range (raw m)
    refine ⟨A, ?_, ?_⟩
    · simpa only [show m+2 = (m+1)+1 by omega, Nat.cast_add_one] using uniform_free m
    intro r color
    obtain ⟨I, hI, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (m+1)) (Fin r)
    letI := hI
    letI := Fintype.ofFinite I
    let s := (Finset.univ : Finset I).toList
    have hs (i : I) : i ∈ s := by simp [s]
    let P : (I → Fin (m+1)) → A := fun f => ⟨word m s f, ⟨s.map f,map_raw m s f⟩⟩
    obtain ⟨l, c, hl⟩ := hHJ (fun f => color (P f))
    obtain ⟨a,d,hd,he⟩ := line_affine m s hs l
    refine ⟨c, Set.range (fun x => P (l x)), ?_, ?_⟩
    · have himg : Subtype.val '' Set.range (fun x => P (l x)) =
          Set.range (fun x : Fin (m+1) => a+x.val*d) := by
        ext y
        constructor
        · rintro ⟨_,⟨x,rfl⟩,rfl⟩
          exact ⟨x,(he x).symm⟩
        · rintro ⟨x,rfl⟩
          exact ⟨P (l x),⟨x,rfl⟩,he x⟩
      rw [himg]
      exact ap_range (m+1) a d hd
    · rintro y ⟨x,rfl⟩
      exact hl x

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  obtain ⟨A, hfree, hcolor⟩ := Birch.uniform_witness k hk
  exact ⟨A, hfree, hcolor r⟩
