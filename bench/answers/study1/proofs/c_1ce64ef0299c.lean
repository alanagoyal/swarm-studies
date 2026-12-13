import FormalConjectures.ErdosProblems.«948»

/-! A mixed-radix colouring for bounded-growth finite sums. -/
namespace Packet948


def marked (D : ℕ → ℕ) (x i : ℕ) : Prop := D i ≤ x % D (i+1)
def ends (D : ℕ → ℕ) (x : ℕ) : Set ℕ :=
  {i | marked D x i ∧ ¬ marked D x (i+1)}

lemma unmarked {D : ℕ → ℕ} {x i : ℕ} (h : x < D i) : ¬ marked D x i := by
  unfold marked
  have := Nat.mod_le x (D (i+1))
  omega

lemma finiteEnds (D : ℕ → ℕ) (inc : StrictMono D) (x : ℕ) : (ends D x).Finite := by
  apply (Set.finite_Iic x).subset
  intro i hi
  have h' := Nat.mod_le x (D (i+1))
  have hm : D i ≤ x % D (i+1) := hi.1
  change i ≤ x
  exact le_trans (inc.id_le i) (le_trans hm h')

lemma addPacket {D : ℕ → ℕ} (inc : StrictMono D)
    (divs : ∀ {i j}, i ≤ j → D i ∣ D j)
    {x b p : ℕ} (hx : x < D p) (hb : D (p+1) ≤ b)
    (hd : D (p+1) ∣ b) (hu : x+b < D (p+3)) :
    (ends D (x+b)).ncard = (ends D x).ncard + 1 := by
  classical
  have stable (i : ℕ) (hi : i ≤ p) : marked D (x+b) i ↔ marked D x i := by
    have dv : D (i+1) ∣ b := dvd_trans (divs (by omega)) hd
    unfold marked
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, Nat.add_zero, Nat.mod_mod]
  have low (i : ℕ) (hi : p ≤ i) : ¬marked D x i :=
    unmarked (lt_of_lt_of_le hx (inc.monotone hi))
  have gap : ¬marked D (x+b) p := fun h => low p le_rfl ((stable p le_rfl).mp h)
  have high (i : ℕ) (hi : p+3 ≤ i) : ¬ marked D (x+b) i :=
    unmarked (lt_of_lt_of_le hu (inc.monotone hi))
  let t := if x+b < D (p+2) then p+1 else p+2
  have ht : p < t := by dsimp [t]; split <;> omega
  have htno : t ∉ ends D x := fun h => low t ht.le h.1
  have eqs : ends D (x+b) = insert t (ends D x) := by
    ext i
    change (marked D (x+b) i ∧ ¬marked D (x+b) (i+1)) ↔
      i = t ∨ (marked D x i ∧ ¬marked D x (i+1))
    by_cases hip : i < p
    · rw [stable i (by omega), stable (i+1) (by omega)]
      simp [show i ≠ t by omega]
    by_cases he : i = p
    · subst i
      simp [gap, low p le_rfl, show p ≠ t by omega]
    have li := low i (by omega)
    simp only [li, false_and, or_false]
    by_cases hh : x+b < D (p+2)
    · have h1 : marked D (x+b) (p+1) := by
        unfold marked
        rw [Nat.mod_eq_of_lt hh]
        omega
      have hlo (j : ℕ) (hj : p+2 ≤ j) : ¬ marked D (x+b) j :=
        unmarked (lt_of_lt_of_le hh (inc.monotone hj))
      by_cases hi : i = p+1
      · subst i
        simp [h1, hlo (p+1+1) (by omega), t, hh]
      · simp [hlo i (by omega), t, hh, hi]
    · have h2 : marked D (x+b) (p+2) := by
        unfold marked
        rw [Nat.mod_eq_of_lt hu]
        omega
      by_cases hi : i = p+1
      · subst i
        simp [h2, t, hh] <;> omega
      by_cases hi' : i = p+2
      · subst i
        simp [h2, high (p+2+1) (by omega), t, hh]
      · simp [high i (by omega), t, hh, hi']
  rw [eqs]
  have hfin := finiteEnds D inc x
  first | exact Set.ncard_insert_of_notMem htno hfin | exact Set.ncard_insert_of_not_mem htno hfin | exact?



def scale (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let d := scale f n
           d * (2 + (Finset.range (2*d+1)).sup f)

lemma scale_pos (f : ℕ → ℕ) (n : ℕ) : 0 < scale f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    change 0 < scale f n * (2 + _)
    exact Nat.mul_pos ih (by omega)

lemma scale_inc (f : ℕ → ℕ) : StrictMono (scale f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change scale f i < scale f i * (2 + _)
  nth_rw 1 [← Nat.mul_one (scale f i)]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (scale_pos f i)

lemma scale_divs (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : scale f i ∣ scale f j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact dvd_trans ih (show scale f j ∣ scale f (j+1) from ⟨_, rfl⟩)

lemma scale_room (f : ℕ → ℕ) {n i x q : ℕ} (hn : n ≤ 2 * scale f i)
    (hx : x < scale f i) (hq : q ≤ scale f i) :
    x + q * f n < scale f (i+1) := by
  have hf : f n ≤ (Finset.range (2*scale f i+1)).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  have hm := Nat.mul_le_mul hq hf
  change x + q * f n < scale f i * (2 + _)
  rw [Nat.mul_add]
  omega

lemma eventually_pos {a : ℕ → ℤ} (ha : StrictMono a) :
    ∃ L : ℕ, ∀ i ≥ L, 0 < a i := by
  have grow (i : ℕ) : a 0 + (i : ℤ) ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh : a i < a (i+1) := ha (Nat.lt_succ_self i)
      change a 0 + ((i + 1 : ℕ) : ℤ) ≤ a (i+1)
      rw [Nat.cast_add, Nat.cast_one]
      omega
  refine ⟨(-a 0).toNat+1, ?_⟩
  intro i hi
  have := grow i
  omega



lemma packet_interval (a : ℕ → ℤ) (ha : StrictMono a) (L q n F : ℕ)
    (hq : 0 < q) (hn : 2*q ≤ n) (hl : L ≤ n-q) (hp : ∀ i ≥ L, 0 < a i)
    (hf : a n < F) :
    ∃ (S : Finset ℕ) (b : ℕ), S.Nonempty ∧ (∀ i ∈ S, n-q ≤ i) ∧
      (∑ i ∈ S, a i) = (b : ℤ) ∧ q ≤ b ∧ q ∣ b ∧ b ≤ q*F := by
  classical
  let u (i : ℕ) := (a i).toNat
  let P (t : ℕ) := ∑ i ∈ Finset.range (n-q+t), u i
  let g (t : Fin (q+1)) : Fin q := ⟨P t % q, Nat.mod_lt _ hq⟩
  have hc : Fintype.card (Fin q) < Fintype.card (Fin (q+1)) := by simp
  have coll : ∃ v w, v ≠ w ∧ g v = g w := by
    exact Fintype.exists_ne_map_eq_of_card_lt g hc
  obtain ⟨v,w,hvw,heq⟩ := coll
  have pair : ∃ v w : Fin (q+1), v < w ∧ g v = g w := by
    rcases lt_or_gt_of_ne hvw with h|h
    · exact ⟨_,_,h,heq⟩
    · exact ⟨_,_,h,heq.symm⟩
  obtain ⟨v,w,hvw,heq⟩ := pair
  let S := Finset.Ico (n-q+v.val) (n-q+w.val)
  have vlt : v.val < w.val := hvw
  have wle := w.isLt
  have Sne : S.Nonempty := ⟨n-q+v.val, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have bounds (i : ℕ) (hi : i ∈ S) : n-q ≤ i ∧ i ≤ n := by
    have hi' : n-q+v.val ≤ i ∧ i < n-q+w.val := Finset.mem_Ico.mp hi
    constructor <;> omega
  have upos (i : ℕ) (hi : i ∈ S) : 0 < u i := by
    have := hp i (le_trans hl (bounds i hi).1)
    dsimp [u]
    omega
  let b := ∑ i ∈ S, u i
  have hpos : 0 < b := by
    exact Finset.sum_pos upos Sne
  have he : P v + b = P w := by
    have hle : n-q+v.val ≤ n-q+w.val := by omega
    dsimp [P,b,S]
    exact Finset.sum_range_add_sum_Ico u hle
  have hmod : P v % q = P w % q := congrArg Fin.val heq
  have hd : q ∣ b := by
    refine ⟨P w / q - P v / q, ?_⟩
    have hv := Nat.mod_add_div (P v) q
    have hw := Nat.mod_add_div (P w) q
    rw [Nat.mul_sub]
    omega
  refine ⟨S,b,Sne,fun i hi => (bounds i hi).1,?_,Nat.le_of_dvd hpos hd,hd,?_⟩
  · dsimp [b]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := hp i (le_trans hl (bounds i hi).1)
    simp [u, Int.toNat_of_nonneg (by omega : 0 ≤ a i)]
  · have ub (i : ℕ) (hi : i ∈ S) : u i ≤ F := by
      have := ha.monotone (bounds i hi).2
      dsimp [u]
      omega
    have hsum : (∑ i ∈ S, u i) ≤ ∑ _i ∈ S, F := Finset.sum_le_sum ub
    have hcard : S.card ≤ q := by
      simp only [S, Nat.card_Ico]
      omega
    calc
      b ≤ ∑ _i ∈ S, F := hsum
      _ = S.card * F := by simp
      _ ≤ q*F := Nat.mul_le_mul_right F hcard



lemma extend_step (f D : ℕ → ℕ) (inc : StrictMono D) (pos : ∀ i, 0 < D i)
    (room : ∀ {n i x q : ℕ}, n ≤ 2 * D i → x < D i → q ≤ D i →
      x + q * f n < D (i+1))
    (a : ℕ → ℤ) (hits : {n | a n < f n}.Infinite)
    (L : ℕ)
    (packet : ∀ (q n : ℕ), 0 < q → 2*q ≤ n → L ≤ n-q → a n < f n →
      ∃ (S : Finset ℕ) (b : ℕ), S.Nonempty ∧ (∀ i ∈ S, n-q ≤ i) ∧
      (∑ i ∈ S, a i) = (b : ℤ) ∧ q ≤ b ∧ q ∣ b ∧ b ≤ q*f n)
    (x M : ℕ) :
    ∃ (S : Finset ℕ) (b p : ℕ), S.Nonempty ∧ (∀ i ∈ S, M < i) ∧
      (∑ i ∈ S, a i) = (b : ℤ) ∧ x < D p ∧ D (p+1) ≤ b ∧
      D (p+1) ∣ b ∧ x+b < D (p+3) := by
  classical
  let B := x+M+L+3
  obtain ⟨n,hmem,hn⟩ := hits.exists_gt (2*D B)
  have ex : ∃ s, n < 2 * D s := by
    refine ⟨n+1,?_⟩
    have hnD : n+1 ≤ D (n+1) := inc.id_le _
    omega
  let s := Nat.find ex
  have hs : n < 2*D s := Nat.find_spec ex
  have hBs : B < s := by
    by_contra! hh
    have := inc.monotone hh
    omega
  let p := s-2
  have htwo : 2 ≤ s := by dsimp [B] at hBs; omega
  have hsp : p+2 = s := by dsimp [p]; omega
  have hpb : B ≤ p+1 := by omega
  have hax : x < D p := by
    have hpD : p ≤ D p := inc.id_le _
    change x+M+L+3 ≤ p+1 at hpb
    omega
  have small : 2*D (p+1) ≤ n := by
    have hh : p+1 < Nat.find ex := by change p+1 < s; omega
    have := Nat.find_min ex hh
    omega
  have hhq : p+1 ≤ D (p+1) := inc.id_le _
  have hml : M < n-D (p+1) ∧ L ≤ n-D (p+1) := by
    change x+M+L+3 ≤ p+1 at hpb
    constructor <;> omega
  obtain ⟨S,b,hne,hlo,he,hle,hd,hup⟩ :=
    packet (D (p+1)) n (pos _) small hml.2 hmem
  refine ⟨S,b,p,hne,fun i hi => lt_of_lt_of_le hml.1 (hlo i hi),he,hax,hle,hd,?_⟩
  have hroom : x+D (p+1)*f n < D ((p+2)+1) := by
    apply room
    · rw [hsp]
      omega
    · exact lt_of_lt_of_le hax (inc.monotone (by omega))
    · exact inc.monotone (by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_left hup x) hroom

end Packet948

open Packet948

theorem Packet948.allCounts (f : ℕ → ℕ) :
    ∃ H : ℤ → ℕ, ∀ a : ℕ → ℤ, StrictMono a → {n | a n < f n}.Infinite →
      ∀ M r : ℕ, 0 < r → ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, M < i) ∧
        H (∑ i ∈ S, a i) = r := by
  classical
  let D := scale f
  have inc : StrictMono D := scale_inc f
  refine ⟨fun z => (ends D z.toNat).ncard, ?_⟩
  intro a ha hh M r hrpos
  obtain ⟨L,hpos⟩ := eventually_pos ha
  have reach (r : ℕ) : ∃ (S : Finset ℕ) (x : ℕ), (∑ i ∈ S, a i) = (x : ℤ) ∧
      (ends D x).ncard = r ∧ (0 < r → S.Nonempty) ∧ (∀ i ∈ S, M < i) := by
    induction r with
    | zero =>
      have hempty : ends D 0 = ∅ := by
        ext i
        constructor
        · intro hi
          exact (unmarked (D := D) (scale_pos f i) hi.1).elim
        · intro hi
          exact False.elim hi
      exact ⟨∅,0,by simp,by simp [hempty],by omega,by simp⟩
    | succ r ih =>
      obtain ⟨S,x,hs,hr,_,hS⟩ := ih
      obtain ⟨T,b,p,hne,hlo,he,hx,hb,hd,hu⟩ :=
        extend_step f D inc (scale_pos f) (fun hn hx hq => scale_room f hn hx hq)
          a hh L (fun q n hq hn hl hf => packet_interval a ha L q n (f n) hq hn hl hpos hf)
          x (max M (S.sup id))
      have disj : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro i hi ht
        have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
        exact (Nat.not_lt_of_ge hle) (lt_of_le_of_lt (Nat.le_max_right _ _) (hlo i ht))
      refine ⟨S ∪ T,x+b,?_,?_,(fun _ => ?_),?_⟩
      · rw [Finset.sum_union disj, hs, he, Nat.cast_add]
      · exact (addPacket inc (fun h => scale_divs f h) hx hb hd hu).trans (by omega)
      · obtain ⟨i,hi⟩ := hne
        exact ⟨i,Finset.mem_union_right _ hi⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hS i hi
        · exact lt_of_le_of_lt (Nat.le_max_left _ _) (hlo i hi)
  obtain ⟨S,x,hs,hr,hne,hM⟩ := reach r
  refine ⟨S,hne hrpos,hM,?_⟩
  change (ends D (∑ i ∈ S, a i).toNat).ncard = r
  rw [hs, Int.toNat_natCast]
  exact hr

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f,k,hk,guarantee⟩
  obtain ⟨H,hH⟩ := Packet948.allCounts f
  let col (z : ℤ) : Fin k := ⟨H z % k, Nat.mod_lt _ hk⟩
  obtain ⟨a,ha,hh,c,avoid⟩ := guarantee col
  obtain ⟨S,hne,_,hr⟩ := hH a ha hh 0 (c.val+k) (by omega)
  apply avoid S hne
  apply Fin.ext
  change H (∑ i ∈ S, a i) % k = c.val
  simp [hr, Nat.mod_eq_of_lt c.isLt]

theorem Submission.monochromatic : type_of% @Erdos948.erdos_948.variants.monochromatic := by
  rintro ⟨f, k, hk, h⟩
  apply Submission.result
  refine ⟨f, k, by omega, ?_⟩
  intro col
  obtain ⟨a, ha, hh, c, hc⟩ := h col
  let d : Fin k := if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hcd : c ≠ d := by
    intro he
    have hv := congrArg Fin.val he
    by_cases h0 : c.val = 0 <;> simp [d, h0] at hv
  exact ⟨a, ha, hh, d, fun S hS => by rw [hc S hS]; exact hcd⟩
