import FormalConjectures.ErdosProblems.«948»
/-! A mixed-radix colouring for Erdős Problem 948. -/
namespace Birch
open Finset

private def digits (B : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => digits B n x + if x % B n = x % B (n+1) then 0 else 1

private theorem digit_congr {B : ℕ → ℕ} (hd : ∀ j, B j ∣ B (j+1)) {n x y : ℕ}
    (he : x % B n = y % B n) : digits B n x = digits B n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he' := congrArg (fun t => t % B n) he
    simp only [Nat.mod_mod_of_dvd _ (hd n)] at he'
    simp only [digits, ih he', he', he]

private theorem digit_stable {B : ℕ → ℕ} (hm : StrictMono B) {m n x : ℕ}
    (hx : x < B m) (hn : m ≤ n) : digits B n x = digits B m x := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h1 := hx.trans_le (hm.monotone hi)
    have h2 := h1.trans (hm (Nat.lt_succ_self i))
    simp [digits, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, ih]

private def weight (B : ℕ → ℕ) (x : ℕ) := digits B (x+1) x

private theorem weight_eq {B : ℕ → ℕ} (hm : StrictMono B) {x n : ℕ}
    (h : x < B n) : weight B x = digits B n x := by
  unfold weight
  rcases le_total n (x+1) with h' | h'
  · exact digit_stable hm h h'
  · apply Eq.symm
    exact digit_stable hm (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (hm.id_le _)) h'

private theorem weight_step {B : ℕ → ℕ} (hm : StrictMono B) (hd : ∀ j, B j ∣ B (j+1))
    {j x z : ℕ} (hx : x < B j) (hz : B j ≤ z) (hz' : z < B (j+2))
    (he : z % B j = x) :
    weight B x + 1 ≤ weight B z ∧ weight B z ≤ weight B x + 2 := by
  have eqd := digit_congr hd (he.trans (Nat.mod_eq_of_lt hx).symm)
  rw [weight_eq hm hx, weight_eq hm hz']
  simp only [digits, eqd, he, Nat.mod_eq_of_lt hz']
  split <;> split <;> omega

private def places (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let b := places f n
           b * (2 + 2 * (Finset.range (2*b+1)).sup f)

private theorem places_pos (f : ℕ → ℕ) (n : ℕ) : 0 < places f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    unfold places
    exact Nat.mul_pos ih (by omega)

private theorem places_mono (f : ℕ → ℕ) : StrictMono (places f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp := places_pos f n
  change places f n < places f n * (2 + 2 * _)
  calc
    places f n < places f n * 2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem places_dvd (f : ℕ → ℕ) (j : ℕ) : places f j ∣ places f (j+1) :=
  dvd_mul_right _ _

private theorem places_large (f : ℕ → ℕ) {j n : ℕ} (hn : n ≤ 2*places f j) :
    places f j + places f j * f n < places f (j+1) := by
  have hmem : n ∈ Finset.range (2*places f j+1) := by simpa using hn
  have hbig := Finset.le_sup (f := f) hmem
  have hp := places_pos f j
  change _ < places f j * (2 + 2 * _)
  calc
    _ = places f j * (1 + f n) := by rw [Nat.mul_add, Nat.mul_one]
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hp

private theorem cover {B : ℕ → ℕ} (hm : StrictMono B) {n u : ℕ} (hu : 2 * B (u+1) ≤ n) :
    ∃ j, u < B j ∧ 2 * B j ≤ n ∧ n < 2 * B (j+1) := by
  have ex : ∃ i, n < 2 * B i := ⟨n+1, by have hB : n+1 ≤ B (n+1) := hm.id_le _; omega⟩
  have h := Nat.find_spec ex
  have hl : u+1 < Nat.find ex := by
    by_contra! h'
    have := hm.monotone h'
    omega
  generalize hh : Nat.find ex = i at h hl
  cases i with
  | zero => omega
  | succ j =>
    refine ⟨j, by have hB : j ≤ B j := hm.id_le _; omega, ?_, h⟩
    have hh' : j < Nat.find ex := by omega
    have := Nat.find_min ex hh'
    omega

private theorem block {M : ℕ} (hM : 0 < M) (b : ℕ → ℕ) (t : ℕ) :
    ∃ l u, t ≤ l ∧ l < u ∧ u ≤ t+M ∧ M ∣ ∑ i ∈ Ico l u, b i := by
  classical
  let p (i : ℕ) := ∑ s ∈ Ico t (t+i), b s
  let g (i : Fin (M+1)) : Fin M := ⟨p i.val % M, Nat.mod_lt _ hM⟩
  have hn : ¬ Function.Injective g := by
    intro h
    have := Fintype.card_le_of_injective g h
    simp at this
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,he,hne⟩ := hn
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Fin (M+1), i < j ∧ g i = g j := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i,j,hij,he⟩
    · exact ⟨j,i,hji,he.symm⟩
  have hv : i.val < j.val := hij
  refine ⟨t+i.val,t+j.val,by omega,by omega,by have := j.isLt; omega,?_⟩
  have hh := congrArg Fin.val he
  change p i.val % M = p j.val % M at hh
  have h1 : t ≤ t+i.val := by omega
  have h2 : t+i.val ≤ t+j.val := by omega
  have hp : p i.val + (∑ s ∈ Ico (t+i.val) (t+j.val), b s) = p j.val := by
    dsimp only [p]
    exact Finset.sum_Ico_consecutive b h1 h2
  refine ⟨p j.val / M - p i.val / M, ?_⟩
  have hui := Nat.mod_add_div (p i.val) M
  have huj := Nat.mod_add_div (p j.val) M
  rw [Nat.mul_sub]
  omega

private theorem reach {P : ℕ → Prop} (step : ∀ w, P w → ∃ v, P v ∧ w+1 ≤ v ∧ v ≤ w+2)
    {w : ℕ} (hw : P w) (goal : ℕ) (h : w ≤ goal) :
    ∃ v, P v ∧ goal ≤ v ∧ v ≤ goal+1 := by
  by_cases he : w = goal
  · exact ⟨w, hw, by omega, by omega⟩
  obtain ⟨v, hv, h1, h2⟩ := step w hw
  by_cases h' : v ≤ goal
  · exact reach step hv goal h'
  · exact ⟨v, hv, by omega, by omega⟩
termination_by goal-w
decreasing_by omega

private theorem walk_colours {P : ℕ → Prop} (start : ∃ w, P w)
    (step : ∀ w, P w → ∃ v, P v ∧ w+1 ≤ v ∧ v ≤ w+2)
    {k : ℕ} (hk : 0 < k) (c : Fin k) : ∃ v, P v ∧ v / 2 % k = c.val := by
  obtain ⟨w, hw⟩ := start
  let q := w*k+c.val
  have hwq : w ≤ 2*q := by
    have h1 : w ≤ w*k := by simpa using Nat.mul_le_mul_left w (show 1 ≤ k by omega)
    dsimp [q]
    omega
  obtain ⟨v,hv,hl,hu⟩ := reach step hw (2*q) hwq
  have he : v/2 = q := by omega
  exact ⟨v, hv, by rw [he, show q = w*k+c.val from rfl, Nat.add_mod]; simp [Nat.mod_eq_of_lt c.isLt]⟩

private theorem eventually_pos (a : ℕ → ℤ) (ha : StrictMono a) : ∃ t, 0 < a t := by
  have h (n : ℕ) : a 0 + n ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : a n < a (n+1) := ha (Nat.lt_succ_self n)
      push_cast
      omega
  exact ⟨(-a 0).toNat+1, by have := h ((-a 0).toNat+1); push_cast at this; omega⟩

private theorem extend (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a)
    (hinf : {n | a n < (f n : ℤ)}.Infinite)
    (S : Finset ℕ) (hpos : ∀ i ∈ S, 0 < a i) :
    ∃ T : Finset ℕ, T.Nonempty ∧ (∀ i ∈ T, 0 < a i) ∧
      weight (places f) (∑ i ∈ S, (a i).toNat) + 1 ≤ weight (places f) (∑ i ∈ T, (a i).toNat) ∧
      weight (places f) (∑ i ∈ T, (a i).toNat) ≤ weight (places f) (∑ i ∈ S, (a i).toNat) + 2 := by
  classical
  let b (i : ℕ) := (a i).toNat
  let x := ∑ i ∈ S, b i
  obtain ⟨v,hv⟩ := eventually_pos a ha
  let t := max v (S.sup id + 1)
  have ht : 0 < a t := hv.trans_le (ha.monotone (le_max_left ..))
  obtain ⟨n, hgood, hn⟩ := hinf.exists_gt (2*places f (max t x+1))
  change a n < (f n : ℤ) at hgood
  obtain ⟨j,hlarge,hlo,hhi⟩ := cover (places_mono f) (le_of_lt hn)
  have htx : t < places f j := (le_max_left ..).trans_lt hlarge
  have hx : x < places f j := (le_max_right ..).trans_lt hlarge
  obtain ⟨l,u,htl,hlu,hu,hdiv⟩ := block (places_pos f j) b t
  let D := Ico l u
  let y := ∑ i ∈ D, b i
  have hD : D.Nonempty := ⟨l, Finset.mem_Ico.mpr ⟨le_rfl,hlu⟩⟩
  have hidx {i} (hi : i ∈ D) : t ≤ i ∧ i ≤ n := by
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    omega
  have hplus {i} (hi : i ∈ D) : 0 < a i := ht.trans_le (ha.monotone (hidx hi).1)
  have hy : 0 < y := Finset.sum_pos (fun i hi => by have := hplus hi; dsimp [b]; omega) hD
  have hymin : places f j ≤ y := Nat.le_of_dvd hy hdiv
  have hymax : y ≤ places f j * f n := by
    calc
      y ≤ ∑ i ∈ D, f n := Finset.sum_le_sum (fun i hi => by
        have := ha.monotone (hidx hi).2
        dsimp [b]
        omega)
      _ = (u-l) * f n := by simp [D]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hm := places_mono f
  have hB : places f j < places f (j+1) := hm (Nat.lt_succ_self j)
  have hb : places f (j+1) + places f (j+1) * f n < places f (j+2) :=
    places_large (j := j+1) f (le_of_lt hhi)
  have hmul := Nat.mul_le_mul_right (f n) (le_of_lt hB)
  have hbound : x+y < places f (j+2) := by omega
  have hres : (x+y) % places f j = x := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.mod_eq_of_lt hx, Nat.add_zero, Nat.mod_eq_of_lt hx]
  have hs := weight_step hm (places_dvd f) hx (show places f j ≤ x+y by omega) hbound hres
  have hdis : Disjoint S D := Finset.disjoint_left.mpr (by
    intro i hi hi'
    have h1 : i ≤ S.sup id := Finset.le_sup (f := id) hi
    have h2 := (hidx hi').1
    dsimp [t] at h2
    omega)
  refine ⟨S ∪ D, ?_, ?_, ?_⟩
  · exact hD.mono Finset.subset_union_right
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hpos i h
    · exact hplus h
  · simpa only [Finset.sum_union hdis] using hs

theorem finish : type_of% @Erdos948.erdos_948 := by
  classical
  rintro ⟨f,k,hk,h⟩
  let col (z : ℤ) : Fin k := ⟨weight (places f) z.toNat / 2 % k, Nat.mod_lt _ hk⟩
  obtain ⟨a,ha,hinf,c,havoid⟩ := h col
  let P (w : ℕ) := ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, 0 < a i) ∧
    weight (places f) (∑ i ∈ S, (a i).toNat) = w
  obtain ⟨t,ht⟩ := eventually_pos a ha
  have hstart : ∃ w, P w :=
    ⟨_,{t},Finset.singleton_nonempty _,by simpa using ht,rfl⟩
  have hstep : ∀ w, P w → ∃ v, P v ∧ w+1 ≤ v ∧ v ≤ w+2 := by
    rintro _ ⟨S,_,hp,rfl⟩
    obtain ⟨T,hT,hp',hl,hu⟩ := extend f a ha hinf S hp
    exact ⟨_,⟨T,hT,hp',rfl⟩,hl,hu⟩
  obtain ⟨_,⟨S,hS,hpos,rfl⟩,hc⟩ := walk_colours hstart hstep hk c
  apply havoid S hS
  apply Fin.ext
  have he : ((∑ i ∈ S, (a i).toNat : ℕ) : ℤ) = ∑ i ∈ S, a i := by
    push_cast
    exact Finset.sum_congr rfl (fun i hi => Int.toNat_of_nonneg (hpos i hi).le)
  change weight (places f) (∑ i ∈ S, a i).toNat / 2 % k = c.val
  rw [← he, Int.toNat_natCast]
  exact hc

end Birch

theorem Submission.result : type_of% @Erdos948.erdos_948 := Birch.finish
