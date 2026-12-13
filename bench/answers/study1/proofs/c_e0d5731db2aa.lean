import FormalConjectures.ErdosProblems.«948»

/-! A colouring by recursively removing the two largest size ranges. -/

namespace E948Proof

structure Scale where
  B : ℕ → ℕ
  start : B 0 = 1
  inc : StrictMono B
  divides : ∀ j, B j ∣ B (j+1)

theorem window (b : Scale) {n : ℕ} (hn : 0 < n) :
    ∃ j, b.B j ≤ n ∧ n < b.B (j+1) := by
  have H : ∃ i, n < b.B i := ⟨n+1, lt_of_lt_of_le (Nat.lt_succ_self n) (b.inc.id_le (n+1))⟩
  have hs := Nat.find_spec H
  cases he : Nat.find H with
  | zero => rw [he, b.start] at hs; omega
  | succ j =>
    refine ⟨j, ?_, by simpa [he] using hs⟩
    have hlt : j < Nat.find H := by omega
    have hmin := Nat.find_min H hlt
    exact le_of_not_gt hmin

noncomputable def tier (b : Scale) (n : ℕ) : ℕ :=
  if hn : 0 < n then Classical.choose (window b hn) else 0

theorem tier_spec (b : Scale) {n : ℕ} (hn : 0 < n) :
    b.B (tier b n) ≤ n ∧ n < b.B (tier b n + 1) := by
  simpa [tier, hn] using Classical.choose_spec (window b hn)

noncomputable def rank (b : Scale) (n : ℕ) : ℕ :=
  if h : n % b.B (tier b n - 1) < n then rank b (n % b.B (tier b n - 1)) + 1 else 0
termination_by n

theorem rank_step (b : Scale) {j x y : ℕ} (hx : x < b.B (j-1))
    (hy : 0 < y) (hd : b.B j ∣ y) (hu : x+y < b.B (j+2)) :
    rank b (x+y) = rank b x + 1 := by
  have hpos : 0 < x+y := by omega
  obtain ⟨hL,hR⟩ := tier_spec b hpos
  have hj : b.B j ≤ y := Nat.le_of_dvd hy hd
  have htL : j ≤ tier b (x+y) := by
    by_contra! hh
    have hb := b.inc.monotone (show tier b (x+y)+1 ≤ j by omega)
    omega
  have htR : tier b (x+y) ≤ j+1 := by
    by_contra! hh
    have hb := b.inc.monotone (show j+2 ≤ tier b (x+y) by omega)
    omega
  let t := tier b (x+y) - 1
  have hlo : j-1 ≤ t := by dsimp [t]; omega
  have hhi : t ≤ j := by dsimp [t]; omega
  have hd' : b.B t ∣ b.B j := by
    rcases eq_or_lt_of_le hhi with he|he
    · rw [he]
    · have he' : j = t+1 := by omega
      simpa only [← he'] using b.divides t
  have hx' : x < b.B t := hx.trans_le (b.inc.monotone hlo)
  have hr : (x+y) % b.B t = x := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd'.trans hd), Nat.add_zero,
      Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hx']
  have hdec : (x+y) % b.B t < x+y := by omega
  rw [rank.eq_def b (x+y), dif_pos hdec]
  change rank b ((x+y) % b.B t) + 1 = _
  rw [hr]
  
def thresholds (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => thresholds f i * ((Finset.range (2 * thresholds f i + 2)).sup f + 2)

theorem thresholds_pos (f : ℕ → ℕ) (i : ℕ) : 0 < thresholds f i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => rw [thresholds]; positivity

def scales (f : ℕ → ℕ) : Scale where
  B := thresholds f
  start := rfl
  inc := strictMono_nat_of_lt_succ fun i => by
    have h := thresholds_pos f i
    conv_rhs => rw [thresholds]
    nlinarith [Nat.zero_le ((Finset.range (2 * thresholds f i + 2)).sup f)]
  divides := fun j => by
    exact ⟨_, rfl⟩

theorem upper_bound (f : ℕ → ℕ) (j n x y : ℕ)
    (hn : n / 2 < (scales f).B (j+1)) (hx : x < (scales f).B (j-1))
    (hy : y ≤ (scales f).B j * f n) :
    x+y < (scales f).B (j+2) := by
  let d := (scales f).B (j+1)
  have hmem : n ∈ Finset.range (2*d+2) := by
    apply Finset.mem_range.mpr
    dsimp [d]
    omega
  have hmax : f n ≤ (Finset.range (2*d+2)).sup f := Finset.le_sup hmem
  have h1 : (scales f).B j ≤ d := (scales f).inc.monotone (by omega)
  have h2 : (scales f).B (j-1) ≤ d := (scales f).inc.monotone (by omega)
  have h3 := hy.trans (Nat.mul_le_mul h1 hmax)
  change x+y < d * ((Finset.range (2*d+2)).sup f + 2)
  nlinarith

theorem repeated_residue {d : ℕ} (hd : 0 < d) (P : ℕ → ℕ) :
    ∃ u v, u < v ∧ v ≤ d ∧ P u % d = P v % d := by
  let g : Fin (d+1) → Fin d := fun i => ⟨P i.val % d, Nat.mod_lt _ hd⟩
  obtain ⟨i,l,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hres : P i.val % d = P l.val % d := congrArg Fin.val he
  have hij : i.val ≠ l.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i.val,l.val,h,by have := l.isLt; omega,hres⟩
  · exact ⟨l.val,i.val,h,by have := i.isLt; omega,hres.symm⟩

theorem divisible_block (g : ℕ → ℕ) (q d M : ℕ) (hd : 0 < d)
    (hg : ∀ i, q ≤ i → i < q+d → 0 < g i ∧ g i ≤ M) :
    ∃ T : Finset ℕ, T.Nonempty ∧ (∀ i ∈ T, q ≤ i ∧ i < q+d) ∧
      0 < ∑ i ∈ T, g i ∧ d ∣ (∑ i ∈ T, g i) ∧ (∑ i ∈ T, g i) ≤ d*M := by
  let P := fun t => ∑ i ∈ Finset.range (q+t), g i
  obtain ⟨u,v,hu,hv,he⟩ := repeated_residue hd P
  let T := Finset.Ico (q+u) (q+v)
  have hsub : ∀ i ∈ T, q ≤ i ∧ i < q+d := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
    omega
  have hfirst : q+u ∈ T := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hle : P u ≤ P v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.range_mono; omega
    · simp
  have hsum : (∑ i ∈ T, g i) = P v - P u := by
    have hz := Finset.sum_range_add_sum_Ico g (show q+u ≤ q+v by omega)
    change P u + (∑ i ∈ T, g i) = P v at hz
    omega
  have hD : d ∣ P v - P u := (Nat.modEq_iff_dvd' hle).mp he
  refine ⟨T, ⟨_,hfirst⟩, hsub, ?_, by rwa [hsum], ?_⟩
  · have hl := Finset.single_le_sum (f := g) (fun i _ => Nat.zero_le (g i)) hfirst
    exact lt_of_lt_of_le (hg _ (hsub _ hfirst).1 (hsub _ hfirst).2).1 hl
  · calc
      (∑ i ∈ T, g i) ≤ ∑ _i ∈ T, M := Finset.sum_le_sum fun i hi =>
        (hg i (hsub i hi).1 (hsub i hi).2).2
      _ = (q+v-(q+u))*M := by simp [T]
      _ ≤ d*M := Nat.mul_le_mul_right _ (by omega)

theorem attain (f : ℕ → ℕ) (a : ℕ → ℤ) (ha : StrictMono a)
    (hi : {n | a n < (f n : ℤ)}.Infinite) (m : ℕ) :
    ∃ S : Finset ℕ, (∀ i ∈ S, 0 < a i) ∧
      rank (scales f) (∑ i ∈ S, (a i).toNat) = m := by
  let b := scales f
  have low (i : ℕ) : a 0 + (i : ℤ) ≤ a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt : a i < a (i+1) := ha (Nat.lt_succ_self i)
      push_cast
      omega
  induction m with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.sum_empty]
    rw [rank.eq_def]
    simp
  | succ m ih =>
    obtain ⟨S,hS,hr⟩ := ih
    let x := ∑ i ∈ S, (a i).toNat
    let L := b.B (x+2) + S.sup id + (-a 0).toNat + 1
    obtain ⟨n,hgood,hn⟩ := hi.exists_gt (2*L)
    change a n < (f n : ℤ) at hgood
    have hL : b.B (x+2) ≤ n/2 := by dsimp [L] at hn; omega
    have hD : S.sup id < n/2 := by dsimp [L] at hn; omega
    have hA : (-a 0).toNat < n/2 := by dsimp [L] at hn; omega
    obtain ⟨j,hj,hj'⟩ := window b (show 0 < n/2 by omega)
    have hidx : x+2 ≤ j := by
      by_contra! hh
      have hh' := b.inc.monotone (show j+1 ≤ x+2 by omega)
      omega
    have hx : x < b.B (j-1) := lt_of_lt_of_le (show x < j-1 by omega) (b.inc.id_le (j-1))
    let d := b.B j
    let q := n-d
    have hd : 0 < d := thresholds_pos f j
    have hq : n/2 ≤ q := by dsimp [q,d]; omega
    have hend : q+d ≤ n := by dsimp [q,d]; omega
    have apos (i : ℕ) (h : q ≤ i) : 0 < a i := by
      have := low i
      omega
    have hg : ∀ i, q ≤ i → i < q+d → 0 < (a i).toNat ∧ (a i).toNat ≤ f n := by
      intro i hl hu
      have hp := apos i hl
      have hm := ha.monotone (show i ≤ n by omega)
      omega
    obtain ⟨T,hT,hsub,hpos,hdvd,hy⟩ := divisible_block (fun i => (a i).toNat)
      q d (f n) hd hg
    have hdis : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro i hsi hti
      have his : i ≤ S.sup id := Finset.le_sup (f := id) hsi
      have := (hsub i hti).1
      omega
    have hh := rank_step b hx hpos hdvd (upper_bound f j n x _ hj' hx hy)
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro i h
      rcases Finset.mem_union.mp h with hs|ht
      · exact hS i hs
      · exact apos i (hsub i ht).1
    · rw [Finset.sum_union hdis]
      exact hh.trans (congrArg (·+1) hr)

end E948Proof

theorem Submission.result : type_of% @Erdos948.erdos_948 := by
  intro H
  obtain ⟨f,k,hk,h⟩ := H
  let col : ℤ → Fin k := fun z => ⟨E948Proof.rank (E948Proof.scales f) z.toNat % k,
    Nat.mod_lt _ hk⟩
  obtain ⟨a,ha,hi,c,hc⟩ := h col
  obtain ⟨S,hS,hr⟩ := E948Proof.attain f a ha hi (c.val+k)
  have hne : S.Nonempty := by
    by_contra! h0
    have he : S = ∅ := by simpa using h0
    rw [he,Finset.sum_empty,E948Proof.rank.eq_def] at hr
    simp at hr
    omega
  have hcast : (∑ i ∈ S, a i) = ((∑ i ∈ S, (a i).toNat : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun i hi => (Int.toNat_of_nonneg (hS i hi).le).symm
  apply hc S hne
  apply Fin.ext
  change E948Proof.rank _ (∑ i ∈ S, a i).toNat % k = c.val
  rw [hcast, Int.toNat_natCast, hr, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
