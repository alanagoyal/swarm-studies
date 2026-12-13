import FormalConjectures.ErdosProblems.«948»

/-! A scale construction for finite sums. -/
open Finset
namespace Scale948

def scale (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => scale f j * (2 + (range (2 * scale f j + 1)).sup (fun n => n * f n))

variable (f : ℕ → ℕ)

lemma inc : StrictMono (scale f) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [scale]
  have hp : 0 < scale f j := by
    induction j with
    | zero => simp [scale]
    | succ i ih => rw [scale]; positivity
  nlinarith

lemma lower (j : ℕ) : j < scale f j := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    exact lt_of_le_of_lt ih (inc f (Nat.lt_succ_self j))

lemma divides {i j : ℕ} (h : i ≤ j) : scale f i ∣ scale f j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j h ih =>
    apply dvd_trans ih
    rw [scale]
    exact dvd_mul_right _ _

lemma upper {n j : ℕ} (hn : n ≤ 2 * scale f j) :
    scale f j + n * f n < scale f (j+1) := by
  have h := Finset.le_sup (f := fun m => m * f m)
    (show n ∈ range (2 * scale f j + 1) by simp [hn])
  rw [scale]
  change n * f n ≤ _ at h
  have hp : 1 ≤ scale f j := by have := lower f j; omega
  nlinarith [Nat.mul_le_mul_right (n * f n) hp]

lemma big (x : ℕ) : ∃ j, x < scale f (j+2) :=
  ⟨x, by have := lower f (x+2); omega⟩

def level (x : ℕ) := Nat.find (big f x)

lemma level_le {x j : ℕ} (h : x < scale f (j+2)) : level f x ≤ j :=
  Nat.find_min' (big f x) h

lemma level_lt (x : ℕ) : x < scale f (level f x + 2) :=
  Nat.find_spec (big f x)

lemma small (x : ℕ) (hx : 0 < x) : x % scale f (level f x) < x := by
  apply lt_of_lt_of_le (Nat.mod_lt _ (by have := lower f (level f x); omega))
  by_cases hz : level f x = 0
  · rw [hz, scale]
    exact hx
  · by_contra! h
    have he : level f x - 1 + 2 = level f x + 1 := by omega
    have h' : x < scale f (level f x - 1 + 2) := by
      rw [he]
      exact h.trans (inc f (Nat.lt_succ_self _))
    have := level_le f h'
    omega

def depth (x : ℕ) : ℕ :=
  if hx : 0 < x then depth (x % scale f (level f x)) + 1 else 0
termination_by x
decreasing_by exact small f x hx

lemma advance {r y j : ℕ} (hlarge : r < j - 2) (hy : 0 < y)
    (hd : scale f j ∣ y) (hu : r + y < scale f (j+2)) :
    depth f (r+y) = depth f r + 1 := by
  let t := level f (r+y)
  have ht : t ≤ j := level_le f hu
  have hyt : scale f t ∣ y := dvd_trans (divides f ht) hd
  have hj : scale f j ≤ y := Nat.le_of_dvd hy hd
  have hl : j < t + 2 := (inc f).lt_iff_lt.mp
    (lt_of_le_of_lt (by omega : scale f j ≤ r+y) (level_lt f (r+y)))
  have hr : r < scale f t := by have := lower f t; omega
  have hm : (r+y) % scale f t = r := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hyt, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  rw [depth, dif_pos (by omega : 0 < r+y), hm]

lemma block (a : ℕ → ℕ) (d b n : ℕ) (hd : 0 < d)
    (hbn : b + d ≤ n) (hp : ∀ i, b ≤ i → 0 < a i)
    (hfn : ∀ i, i < n → a i ≤ f n) :
    ∃ T : Finset ℕ, (∀ i ∈ T, b ≤ i) ∧ 0 < ∑ i ∈ T, a i ∧
      d ∣ (∑ i ∈ T, a i) ∧ (∑ i ∈ T, a i) ≤ n * f n := by
  let p := fun x : ℕ => ∑ i ∈ range x, a i
  have hc : (range d).card < (Icc b n).card := by
    rw [card_range, Nat.card_Icc]
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun x => p x % d) (by
      intro i _
      exact mem_range.mpr (Nat.mod_lt _ hd))
  rw [mem_Icc] at hx hy
  have he' : ∃ u v, b ≤ u ∧ u < v ∧ v ≤ n ∧ p u ≡ p v [MOD d] := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,y,hx.1,h,hy.2,he⟩
    · exact ⟨y,x,hy.1,h,hx.2,he.symm⟩
  obtain ⟨u,v,hu,huv,hv,hmod⟩ := he'
  have hsum : p u + (∑ i ∈ Ico u v, a i) = p v := sum_range_add_sum_Ico a huv.le
  refine ⟨Ico u v, fun i hi => hu.trans (mem_Ico.mp hi).1, ?_, ?_, ?_⟩
  · exact Finset.sum_pos (fun i hi => hp i (hu.trans (mem_Ico.mp hi).1))
      ⟨u, mem_Ico.mpr ⟨le_rfl,huv⟩⟩
  · have hdv := (Nat.modEq_iff_dvd' (show p u ≤ p v by omega)).mp hmod
    rwa [show p v - p u = ∑ i ∈ Ico u v, a i by omega] at hdv
  · have h := sum_le_card_nsmul (Ico u v) a (f n)
      (fun i hi => hfn i ((mem_Ico.mp hi).2.trans_le hv))
    rw [Nat.card_Ico, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))

lemma chooseScale {n B : ℕ} (hn : 2 * scale f B < n) :
    ∃ j, B ≤ j ∧ 2 * scale f j ≤ n ∧ n ≤ 2 * scale f (j+1) := by
  have he : ∃ i, n ≤ 2 * scale f i := ⟨n, by have := lower f n; omega⟩
  let i := Nat.find he
  have hi : n ≤ 2 * scale f i := Nat.find_spec he
  have hB : B < i := by
    by_contra! h
    have := (inc f).monotone h
    omega
  have hlt : i-1 < i := by omega
  have hmin : ¬ n ≤ 2 * scale f (i-1) := Nat.find_min he hlt
  refine ⟨i-1, by omega, by omega, ?_⟩
  rwa [show i-1+1=i by omega]

lemma allDepths (a : ℕ → ℤ) (ha : StrictMono a)
    (hinf : {n | a n < f n}.Infinite) (m : ℕ) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < a i) ∧ depth f (∑ i ∈ S, (a i).toNat) = m := by
  have ha' : ∀ i : ℕ, a 0 + i ≤ a i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have his : a i + 1 ≤ a i.succ := ha (Nat.lt_succ_self i)
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add ih (le_refl (1 : ℤ))).trans his
  induction m with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    rw [sum_empty, depth, dif_neg (by decide)]
  | succ m ih =>
    obtain ⟨S,hS,hdep⟩ := ih
    obtain ⟨l,hl⟩ := S.exists_nat_subset_range
    let r := ∑ i ∈ S, (a i).toNat
    let b := l + (-a 0).toNat + 1
    have hb : ∀ i : ℕ, b ≤ i → 0 < a i := by
      intro i hi
      have := ha' i
      dsimp [b] at hi
      omega
    obtain ⟨n,hn,hn'⟩ := hinf.exists_gt (2 * scale f (b+r+3))
    change a n < (f n : ℤ) at hn
    obtain ⟨j,hj,hjn,hnj⟩ := chooseScale f hn'
    have hj' := lower f j
    obtain ⟨T,hT,hpos,hd,hle⟩ := block f (fun i => (a i).toNat) (scale f j) b n
      (by omega) (by omega) (by
        intro i hi
        have := hb i hi
        omega) (by
        intro i hi
        have := ha hi
        omega)
    have hdis : Disjoint S T := by
      refine disjoint_left.mpr ?_
      intro i hsi hti
      have hi1 := mem_range.mp (hl hsi)
      have hi2 := hT i hti
      dsimp [b] at hi2
      omega
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact hS i h
      · exact hb i (hT i h)
    · have hup : r + (∑ i ∈ T, (a i).toNat) < scale f (j+2) := by
        have hu := upper f hnj
        have hj1 := lower f (j+1)
        change scale f (j+1) + n * f n < scale f (j+2) at hu
        omega
      rw [sum_union hdis]
      exact (advance f (by omega : r < j - 2) hpos hd hup).trans (congrArg Nat.succ hdep)

end Scale948

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  rintro ⟨f,k,hk,H⟩
  let col : ℤ → Fin k := fun z =>
    ⟨(Scale948.depth f z.toNat - 1) % k, Nat.mod_lt _ hk⟩
  obtain ⟨a,ha,hi,c,hc⟩ := H col
  obtain ⟨S,hS,hd⟩ := Scale948.allDepths f a ha hi (c.val + 1)
  have hne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty, Scale948.depth, dif_neg (by decide)] at hd
    omega
  have he : (∑ i ∈ S, a i).toNat = ∑ i ∈ S, (a i).toNat := by
    have he' : (∑ i ∈ S, a i) = ((∑ i ∈ S, (a i).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl (fun i hi => (Int.toNat_of_nonneg (hS i hi).le).symm)
    rw [he', Int.toNat_natCast]
  apply hc S hne
  apply Fin.ext
  change (Scale948.depth f (∑ i ∈ S, a i).toNat - 1) % k = c.val
  rw [he, hd, Nat.add_sub_cancel, Nat.mod_eq_of_lt c.isLt]

theorem Submission.monochromatic : type_of% @Erdos948.erdos_948.variants.monochromatic := by
  rintro ⟨f,k,hk,H⟩
  apply Submission.result
  refine ⟨f,k,by omega,?_⟩
  intro col
  obtain ⟨a,ha,hi,c,hc⟩ := H col
  have hd : ∃ d : Fin k, c ≠ d := by
    by_cases h : c.val = 0
    · exact ⟨⟨1,by omega⟩, fun he => by
        have h' : c.val = 1 := congrArg Fin.val he
        omega⟩
    · exact ⟨⟨0,by omega⟩, fun he => h (congrArg Fin.val he)⟩
  obtain ⟨d,hcd⟩ := hd
  exact ⟨a,ha,hi,d,fun S hS => fun he => hcd ((hc S hS).symm.trans he)⟩
