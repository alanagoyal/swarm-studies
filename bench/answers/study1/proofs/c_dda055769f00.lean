import FormalConjectures.ErdosProblems.«948»

/-! A mixed-radix occupied-band colouring for the finite sums problem. -/

open scoped BigOperators
namespace MapleBlocks

theorem interval_collision (a : ℕ → ℤ) (s b : ℕ) (hb : 0 < b) :
    ∃ u v : ℕ, s ≤ u ∧ u < v ∧ v ≤ s+b ∧
      (b : ℤ) ∣ ∑ i ∈ Finset.Ico u v, a i := by
  classical
  letI : NeZero b := ⟨by omega⟩
  let g (i : Fin (b+1)) : ZMod b :=
    ((∑ t ∈ Finset.range (s+i.val), a t : ℤ) : ZMod b)
  have hn : ¬ Function.Injective g := by
    intro hi
    have hc := Fintype.card_le_of_injective g hi
    simp [ZMod.card] at hc
  have he : ∃ i j : Fin (b+1), i < j ∧ g i = g j := by
    by_contra! hn'
    apply hn
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (hn' i j h hij).elim
    · exact h
    · exact (hn' j i h hij.symm).elim
  obtain ⟨i,j,hij,heq⟩ := he
  have hv : i.val < j.val := hij
  have hj := j.isLt
  refine ⟨s+i.val, s+j.val, by omega, by omega, by omega, ?_⟩
  have hzd (x : ℤ) : (x : ZMod b) = 0 ↔ (b : ℤ) ∣ x := by
    apply ZMod.intCast_zmod_eq_zero_iff_dvd
  apply (hzd _).mp
  have hsplit : (∑ t ∈ Finset.range (s+i.val), a t) +
        (∑ t ∈ Finset.Ico (s+i.val) (s+j.val), a t) =
        ∑ t ∈ Finset.range (s+j.val), a t :=
    Finset.sum_range_add_sum_Ico _ (by omega)
  change (((∑ t ∈ Finset.range (s+i.val), a t) : ℤ) : ZMod b) =
      (((∑ t ∈ Finset.range (s+j.val), a t) : ℤ) : ZMod b) at heq
  rw [← hsplit, Int.cast_add] at heq
  linear_combination -heq

theorem block_from_hit {a : ℕ → ℤ} (ha : StrictMono a) {n b : ℕ}
    (hb : 0 < b) (hbn : b ≤ n+1) (hpos : 0 < a (n+1-b))
    {F : ℕ} (hF : a n < (F : ℤ)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, n+1-b ≤ i ∧ i ≤ n) ∧
      (b : ℤ) ∣ ∑ i ∈ S, a i ∧
      0 < ∑ i ∈ S, a i ∧ (∑ i ∈ S, a i) ≤ (b : ℤ) * F := by
  classical
  obtain ⟨u,v,hu,huv,hv,hd⟩ := interval_collision a (n+1-b) b hb
  let S := Finset.Ico u v
  have hS : S.Nonempty := ⟨u, Finset.mem_Ico.mpr ⟨le_rfl, huv⟩⟩
  have hloc (i) (hi : i ∈ S) : n+1-b ≤ i ∧ i ≤ n := by
    have := Finset.mem_Ico.mp hi
    omega
  refine ⟨S, hS, hloc, hd, Finset.sum_pos (fun i hi =>
    hpos.trans_le (ha.monotone (hloc i hi).1)) hS, ?_⟩
  have hcard : S.card ≤ b := by dsimp [S]; rw [Nat.card_Ico]; omega
  calc
    (∑ i ∈ S, a i) ≤ ∑ _i ∈ S, (F : ℤ) :=
      Finset.sum_le_sum fun i hi => (ha.monotone (hloc i hi).2).trans hF.le
    _ = (S.card : ℤ) * F := by simp [nsmul_eq_mul]
    _ ≤ (b : ℤ) * F := by gcongr

theorem late_blocks {a : ℕ → ℤ} (ha : StrictMono a) {f : ℕ → ℕ}
    (hinf : {n : ℕ | a n < (f n : ℤ)}.Infinite)
    {B : ℕ → ℕ} (hB : StrictMono B) (hB0 : 0 < B 0)
    (hstep : ∀ j n, n < 2 * B j → B j * f n < B (j+1)) (M J : ℕ) :
    ∃ j ≥ J, ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, M ≤ i) ∧
      (B j : ℤ) ∣ ∑ i ∈ S, a i ∧
      0 < ∑ i ∈ S, a i ∧ (∑ i ∈ S, a i) < (B (j+2) : ℤ) := by
  classical
  have hid (i : ℕ) : i ≤ B i := hB.id_le i
  have hg (i : ℕ) : a 0 + (i : ℤ) ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : a i < a (i+1) := ha (Nat.lt_succ_self i)
      change a 0 + ((i : ℤ) + 1) ≤ a (i+1)
      omega
  let L := max J (max M (1-a 0).toNat)
  obtain ⟨n, hn, hLn⟩ := hinf.exists_gt (2*B L)
  change a n < (f n : ℤ) at hn
  have hex : ∃ m : ℕ, n < 2 * B (m+1) := ⟨n, by have := hid (n+1); omega⟩
  let j := Nat.find hex
  have hu : n < 2 * B (j+1) := Nat.find_spec hex
  have hLj : L ≤ j := by
    by_contra! ht
    have := hB.monotone (show j+1 ≤ L by omega)
    omega
  have hl : 2 * B j ≤ n := by
    by_contra! hh
    cases hj : j with
    | zero =>
      have := hB.monotone (Nat.zero_le L)
      rw [hj] at hh
      omega
    | succ i =>
      have hh' : n < 2 * B (i+1) := by simpa [hj] using hh
      have hx : j ≤ i := Nat.find_min' hex hh'
      omega
  have hL : J ≤ L ∧ M ≤ L ∧ (1-a 0).toNat ≤ L := by dsimp [L]; omega
  have hbs := hid j
  have hbp := hB0.trans_le (hB.monotone (Nat.zero_le j))
  have hpos : 0 < a (n+1-B j) := by
    have := hg (n+1-B j)
    omega
  obtain ⟨S, hS, hloc, hd, hp, hsum⟩ :=
    block_from_hit ha hbp (by omega : B j ≤ n+1) hpos hn
  refine ⟨j, by omega, S, hS, fun i hi => ?_, hd, hp, ?_⟩
  · have := (hloc i hi).1
    omega
  · have hm := Nat.mul_le_mul_right (f n) (hB.monotone (Nat.le_succ j))
    have hbound := hm.trans_lt (hstep (j+1) n hu)
    have hcast : (B j : ℤ) * f n < (B (j+2) : ℤ) := by exact_mod_cast hbound
    exact hsum.trans_lt hcast

end MapleBlocks
namespace MapleBlocks

def scale (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
      let b := scale f j
      b * (2 + ∑ i ∈ Finset.range (2*b), f i)

theorem scale_pos (f : ℕ → ℕ) (j : ℕ) : 0 < scale f j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    change 0 < scale f j * (2 + ∑ i ∈ Finset.range (2*scale f j), f i)
    positivity

theorem scale_mono (f : ℕ → ℕ) : StrictMono (scale f) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := scale_pos f j
  change scale f j < scale f j * (2 + ∑ i ∈ Finset.range (2*scale f j), f i)
  have hg : 1 < 2 + ∑ i ∈ Finset.range (2*scale f j), f i := by omega
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hg hp

theorem scale_dvd (f : ℕ → ℕ) (j : ℕ) : scale f j ∣ scale f (j+1) :=
  ⟨_, rfl⟩

theorem scale_growth (f : ℕ → ℕ) (j n : ℕ) (hn : n < 2 * scale f j) :
    scale f j * f n < scale f (j+1) := by
  have hs : f n ≤ ∑ i ∈ Finset.range (2*scale f j), f i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_range.mpr hn)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (scale_pos f j)

end MapleBlocks
namespace MapleBlocks

theorem cover_after (M : ℕ) {w : ℤ → ℕ} (hw : w 0 = 0) {a : ℕ → ℤ}
    (hstep : ∀ S : Finset ℕ, (∀ i ∈ S, M ≤ i) → 0 ≤ ∑ i ∈ S, a i →
      ∃ T : Finset ℕ, T.Nonempty ∧ (∀ i ∈ T, M ≤ i) ∧ 0 ≤ ∑ i ∈ T, a i ∧
        w (∑ i ∈ S, a i) < w (∑ i ∈ T, a i) ∧
        w (∑ i ∈ T, a i) ≤ w (∑ i ∈ S, a i) + 2)
    (t : ℕ) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, M ≤ i) ∧ 0 ≤ ∑ i ∈ S, a i ∧
      t+1 ≤ w (∑ i ∈ S, a i) ∧ w (∑ i ∈ S, a i) ≤ t+2 := by
  induction t with
  | zero =>
    obtain ⟨T, hT, ht, hp, hl, hu⟩ := hstep ∅ (by simp) (by simp)
    simp only [Finset.sum_empty, hw] at hl hu
    exact ⟨T, hT, ht, hp, by omega, by omega⟩
  | succ t ih =>
    obtain ⟨S,hS,hs,hp,hl,hu⟩ := ih
    by_cases h : t+2 ≤ w (∑ i ∈ S, a i)
    · exact ⟨S,hS,hs,hp,by omega,by omega⟩
    obtain ⟨T,hT,ht,hp',hl',hu'⟩ := hstep S hs hp
    exact ⟨T,hT,ht,hp',by omega,by omega⟩


end MapleBlocks
namespace MapleBlocks

def truncated (f : ℕ → ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | j+1, x => truncated f j (x % (scale f j : ℤ)) + if x < (scale f j : ℤ) then 0 else 1

def weight (f : ℕ → ℕ) (x : ℤ) := truncated f (x.toNat+1) x

theorem pad (f : ℕ → ℕ) (j r : ℕ) (x : ℤ) (hx : 0 ≤ x)
    (hb : x < (scale f j : ℤ)) : truncated f (j+r) x = truncated f j x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hm := (scale_mono f).monotone (show j ≤ j+r by omega)
    have hh : x < (scale f (j+r) : ℤ) := by omega
    change truncated f (j+r) (x % (scale f (j+r) : ℤ)) +
      (if x < (scale f (j+r) : ℤ) then 0 else 1) = truncated f j x
    rw [Int.emod_eq_of_lt hx hh, if_pos hh, Nat.add_zero, ih]

theorem weight_at (f : ℕ → ℕ) (j : ℕ) (x : ℤ) (hx : 0 ≤ x)
    (hb : x < (scale f j : ℤ)) : weight f x = truncated f j x := by
  have hm : x.toNat+1 ≤ scale f (x.toNat+1) := (scale_mono f).id_le _
  have hxn := Int.toNat_of_nonneg hx
  have ht : x < (scale f (x.toNat+1) : ℤ) := by omega
  unfold weight
  calc
    truncated f (x.toNat+1) x = truncated f ((x.toNat+1)+j) x :=
      (pad f _ _ x hx ht).symm
    _ = truncated f (j + (x.toNat+1)) x := by rw [Nat.add_comm (x.toNat+1) j]
    _ = truncated f j x := pad f _ _ x hx hb

theorem weight_inc (f : ℕ → ℕ) (j : ℕ) (x y : ℤ)
    (hx : 0 ≤ x) (hxB : x < (scale f j : ℤ)) (hy : 0 < y)
    (hyB : y < (scale f (j+2) : ℤ)) (hd : (scale f j : ℤ) ∣ y) :
    weight f x < weight f (x+y) ∧ weight f (x+y) ≤ weight f x + 2 := by
  have hpos : 0 < (scale f j : ℤ) := by exact_mod_cast scale_pos f j
  have hdiv : (scale f j : ℤ) ∣ (scale f (j+1) : ℤ) := by exact_mod_cast scale_dvd f j
  have hdiv2 : (scale f j : ℤ) ∣ (scale f (j+2) : ℤ) := by
    exact_mod_cast (dvd_trans (scale_dvd f j) (scale_dvd f (j+1)))
  obtain ⟨q,hq⟩ := hd
  obtain ⟨r,hr⟩ := hdiv2
  have hqr : q < r := by
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle hpos.le
    linarith only [hh, hq, hr, hyB]
  have hgap := mul_le_mul_of_nonneg_left (show q+1 ≤ r by omega) hpos.le
  have hxy : x+y < (scale f (j+2) : ℤ) := by linarith
  have hqpos : 0 < q := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    omega
  have hbottom : (scale f j : ℤ) ≤ x+y := by
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hpos.le
    linarith
  have hmod : (x+y) % (scale f j : ℤ) = x := by
    rw [hq, Int.add_emod]
    simp [Int.emod_eq_of_lt hx hxB]
  have hnest : (x+y) % (scale f (j+1) : ℤ) % (scale f j : ℤ) = x := by
    calc
      _ = (x+y) % (scale f j : ℤ) := by
        first | apply Int.emod_emod_of_dvd _ hdiv | apply Int.emod_emod_of_dvd <;> assumption | exact?
      _ = x := hmod
  rw [weight_at f _ _ hx hxB, weight_at f _ _ (by omega) hxy]
  simp only [truncated, hnest]
  by_cases htop : x+y < (scale f (j+1) : ℤ)
  · have hposxy : 0 ≤ x+y := by omega
    simp [htop, Int.emod_eq_of_lt hposxy htop, not_lt.mpr hbottom] <;> omega
  · simp only [if_neg htop]
    split <;> omega

end MapleBlocks

namespace Birch
open MapleBlocks

theorem tail_surjective (f : ℕ → ℕ) :
    ∃ χ : ℤ → ℕ, ∀ a : ℕ → ℤ, StrictMono a → {n | a n < f n}.Infinite →
      ∀ M c : ℕ, ∃ S : Finset ℕ, S.Nonempty ∧ (∀ i ∈ S, M ≤ i) ∧ χ (∑ i ∈ S, a i) = c := by
  classical
  let w := weight f
  have hw : w 0 = 0 := by simp [w, weight, truncated, scale]
  have hinc := weight_inc f
  refine ⟨fun z => w z / 2 - 1, ?_⟩
  intro a ha hinf M c
  have hstep (S : Finset ℕ) (hs : ∀ i ∈ S, M ≤ i) (hx : 0 ≤ ∑ i ∈ S, a i) :
      ∃ T : Finset ℕ, T.Nonempty ∧ (∀ i ∈ T, M ≤ i) ∧ 0 ≤ ∑ i ∈ T, a i ∧
        w (∑ i ∈ S, a i) < w (∑ i ∈ T, a i) ∧
        w (∑ i ∈ T, a i) ≤ w (∑ i ∈ S, a i) + 2 := by
    let x := ∑ i ∈ S, a i
    obtain ⟨j,hj,U,hU,hloc,hd,hp,hb⟩ := late_blocks ha hinf (scale_mono f)
      (scale_pos f 0) (scale_growth f) (max M (S.sup id + 1)) (x.toNat + 1)
    have hmx : j ≤ scale f j := (scale_mono f).id_le j
    have hxx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
    have hj' : x.toNat+1 ≤ scale f j := hj.trans hmx
    have hm1 : S.sup id + 1 ≤ max M (S.sup id + 1) := le_max_right _ _
    have hm2 : M ≤ max M (S.sup id + 1) := le_max_left _ _
    have hdis : Disjoint S U := by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hu
      have hh : i ≤ S.sup id := Finset.le_sup (f := id) hi
      have := hloc i hu
      omega
    have hn := hinc j x (∑ i ∈ U, a i) hx (by omega) hp hb hd
    refine ⟨S ∪ U, ?_, ?_, ?_⟩
    · obtain ⟨i,hi⟩ := hU
      exact ⟨i, Finset.mem_union_right _ hi⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact hs i h
      · exact hm2.trans (hloc i h)
    rw [Finset.sum_union hdis]
    exact ⟨add_nonneg hx hp.le, hn⟩
  obtain ⟨S, hS, hs, _, hl, hu⟩ := cover_after M hw hstep (2*c+1)
  refine ⟨S, hS, hs, ?_⟩
  change w (∑ i ∈ S, a i) / 2 - 1 = c
  omega

theorem prescribed_blocks (f : ℕ → ℕ) :
    ∃ χ : ℤ → ℕ, ∀ a : ℕ → ℤ, StrictMono a → {n | a n < f n}.Infinite →
      ∀ g : ℕ → ℕ, ∃ S : ℕ → Finset ℕ,
        (∀ n, (S n).Nonempty ∧ χ (∑ i ∈ S n, a i) = g n) ∧
        ∀ p q, p < q → ∀ i ∈ S p, ∀ j ∈ S q, i < j := by
  classical
  obtain ⟨χ, hχ⟩ := tail_surjective f
  refine ⟨χ, ?_⟩
  intro a ha hinf g
  let F (n L : ℕ) := Classical.choose (hχ a ha hinf L (g n))
  have spec (n L : ℕ) := Classical.choose_spec (hχ a ha hinf L (g n))
  let start : ℕ → ℕ := Nat.rec 0 (fun n L => max (L+1) ((F n L).sup id + 1))
  have rise (n : ℕ) : start n < start (n+1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have mono := (strictMono_nat_of_lt_succ rise).monotone
  refine ⟨fun n => F n (start n), fun n => ⟨(spec n _).1, (spec n _).2.2⟩, ?_⟩
  intro p q hpq i hi j hj
  have hi' : i ≤ (F p (start p)).sup id := Finset.le_sup (f := id) hi
  have stop : (F p (start p)).sup id + 1 ≤ start (p+1) := le_max_right _ _
  have hj' : start q ≤ j := (spec q (start q)).2.1 j hj
  have := mono (show p+1 ≤ q by omega)
  omega

end Birch

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f, k, hk, h⟩
  obtain ⟨χ, hχ⟩ := Birch.tail_surjective f
  obtain ⟨a, ha, hinf, c, hc⟩ := h (fun z => ⟨χ z % k, Nat.mod_lt _ hk⟩)
  obtain ⟨S, hS, _, hv⟩ := hχ a ha hinf 0 c.val
  apply hc S hS
  apply Fin.ext
  change χ (∑ i ∈ S, a i) % k = c.val
  rw [hv, Nat.mod_eq_of_lt c.isLt]
