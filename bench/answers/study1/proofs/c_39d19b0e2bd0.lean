import FormalConjectures.ErdosProblems.«948»

/-! A mixed-radix colouring for Erdős problem 948. -/

namespace Submission

private def major (f : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n+1)).sup f + 1

private theorem le_major {f : ℕ → ℕ} {i n : ℕ} (h : i ≤ n) : f i ≤ major f n := by
  have hh : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  exact (Finset.le_sup (f := f) hh).trans (Nat.le_succ _)

private def B (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => B f i * (4 * major f (2 * B f i) + 2)

private theorem bpos (f : ℕ → ℕ) (i : ℕ) : 0 < B f i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih => simp only [B]; positivity

private theorem bmono (f : ℕ → ℕ) : StrictMono (B f) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change B f i < B f i * (4 * major f (2 * B f i) + 2)
  have hp := bpos f i
  nlinarith [Nat.zero_le (B f i * major f (2 * B f i))]

private theorem bdvd (f : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : B f i ∣ B f j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact ih.trans (dvd_mul_right _ _)

private theorem bex (f : ℕ → ℕ) (n : ℕ) : ∃ i, n < B f i :=
  ⟨n+1, (Nat.lt_succ_self n).trans_le ((bmono f).id_le (n+1))⟩

private noncomputable def cut (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.find (bex f n)

private theorem cut_hi (f : ℕ → ℕ) (n : ℕ) : n < B f (cut f n) :=
  Nat.find_spec (bex f n)

private theorem cut_le (f : ℕ → ℕ) {n i : ℕ} (h : n < B f i) : cut f n ≤ i :=
  Nat.find_min' (bex f n) h

private theorem peel_lt (f : ℕ → ℕ) {n : ℕ} (h : n ≠ 0) :
    n % B f (cut f n - 2) < n := by
  have hp : 0 < cut f n := by
    by_contra! hz
    have hz' : cut f n = 0 := by omega
    have hh := cut_hi f n
    rw [hz'] at hh
    change n < 1 at hh
    omega
  have hl : B f (cut f n - 2) ≤ n := by
    by_contra! hh
    have := cut_le f hh
    omega
  exact lt_of_lt_of_le (Nat.mod_lt _ (bpos f _)) hl

private noncomputable def depth (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + depth f (n % B f (cut f n - 2))
termination_by n
decreasing_by exact peel_lt f h

private theorem extend_depth (f : ℕ → ℕ) {j u v : ℕ}
    (hu : u < B f (j-1)) (hv : 0 < v) (hd : B f j ∣ v) (hb : u+v < B f (j+2)) :
    depth f (u+v) = 1 + depth f u := by
  have hj : B f j ≤ v := Nat.le_of_dvd hv hd
  have hlow : j < cut f (u+v) := by
    by_contra! bad
    have hh := (bmono f).monotone bad
    have hh' := cut_hi f (u+v)
    omega
  have hhigh := cut_le f hb
  let t := cut f (u+v) - 2
  have ht : j-1 ≤ t := by dsimp [t]; omega
  have ht' : t ≤ j := by dsimp [t]; omega
  have hu' := hu.trans_le ((bmono f).monotone ht)
  have hd' : B f t ∣ v := (bdvd f ht').trans hd
  have hm : (u+v) % B f t = u := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd', Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hu']
  rw [depth, dif_neg (by omega)]
  exact congrArg (fun x => 1 + depth f x) hm

private theorem divisible_segment (b : ℕ → ℕ) (L d : ℕ) (hd : 0 < d) :
    ∃ p q, L ≤ p ∧ p < q ∧ q ≤ L+d ∧ d ∣ ∑ i ∈ Finset.Ico p q, b i := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let g (x : Fin (d+1)) : ZMod d := ∑ i ∈ Finset.range (L+x.val), (b i : ZMod d)
  have hc : Fintype.card (ZMod d) < Fintype.card (Fin (d+1)) := by simp [ZMod.card]
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  have ordered (x y : Fin (d+1)) (hxy : x < y) (he : g x = g y) :
      ∃ p q, L ≤ p ∧ p < q ∧ q ≤ L+d ∧ d ∣ ∑ i ∈ Finset.Ico p q, b i := by
    have hl : x.val < y.val := hxy
    have hy := y.isLt
    refine ⟨L+x.val,L+y.val,by omega,by omega,by omega,?_⟩
    have hh := Finset.sum_range_add_sum_Ico (fun i => (b i : ZMod d))
      (show L+x.val ≤ L+y.val by omega)
    change (∑ i ∈ Finset.range (L+x.val), (b i : ZMod d)) =
      (∑ i ∈ Finset.range (L+y.val), (b i : ZMod d)) at he
    rw [← he] at hh
    have hz : (∑ i ∈ Finset.Ico (L+x.val) (L+y.val), (b i : ZMod d)) = 0 :=
      add_left_cancel (hh.trans (add_zero _).symm)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hz
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered x y h he
  · exact ordered y x h he.symm

private theorem large_band (f : ℕ → ℕ) {good : Set ℕ} (hg : good.Infinite) (t : ℕ) :
    ∃ n j, n ∈ good ∧ t < B f (j-1) ∧ 2 * B f j ≤ n ∧ n < 2 * B f (j+1) := by
  obtain ⟨n,hn,hbig⟩ := hg.exists_gt (2 * B f (t+2))
  have he : B f (t+2) ≤ n/2 := by omega
  have hc : t+2 < cut f (n/2) := by
    by_contra! bad
    have hh := (bmono f).monotone bad
    have hh' := cut_hi f (n/2)
    omega
  let j := cut f (n/2) - 1
  have hj : j+1 = cut f (n/2) := by dsimp [j]; omega
  have hjt : t < j-1 := by dsimp [j]; omega
  have h1 : B f j ≤ n/2 := by
    by_contra! h
    have := cut_le f h
    omega
  have h2 := cut_hi f (n/2)
  rw [← hj] at h2
  exact ⟨n,j,hn,hjt.trans_le ((bmono f).id_le _),by omega,by omega⟩

private theorem index_bound {a : ℕ → ℤ} (ha : StrictMono a) (n : ℕ) :
    a 0 + (n : ℤ) ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a 0 + ((n.succ : ℕ) : ℤ) = (a 0 + (n : ℤ)) + 1 := by simp [Nat.cast_succ, add_assoc]
      _ ≤ a n + 1 := by omega
      _ ≤ a n.succ := by
        have hh : a n < a n.succ := ha (Nat.lt_succ_self n)
        omega

private theorem packet (f : ℕ → ℕ) {a : ℕ → ℤ} (ha : StrictMono a)
    (hg : {n | a n < (f n : ℤ)}.Infinite) (u cutoff : ℕ) :
    ∃ (T : Finset ℕ) (v : ℕ), T.Nonempty ∧ (∀ i ∈ T, cutoff < i) ∧
      (∑ i ∈ T, a i) = (v : ℤ) ∧
      ∀ w ≤ u, depth f (w+v) = 1 + depth f w := by
  classical
  let t := u + cutoff + (-(a 0)).toNat + 1
  obtain ⟨n,j,hn,ht,hlo,hhi⟩ := large_band f hg t
  change a n < (f n : ℤ) at hn
  have hm : B f (j-1) ≤ B f j := (bmono f).monotone (by omega)
  have hu : u < B f (j-1) := by dsimp [t] at ht; omega
  let d := B f j
  let L := n-d
  have hL : d ≤ L := by dsimp [L,d]; omega
  have hLn : L+d = n := by dsimp [L,d]; omega
  let b := fun i => (a i).toNat
  obtain ⟨p,q,hp,hpq,hq,hd⟩ := divisible_segment b L d (bpos f j)
  let T := Finset.Ico p q
  have hpos (i : ℕ) (hi : i ∈ T) : 0 < a i := by
    have hl := (Finset.mem_Ico.mp hi).1
    have hh := index_bound ha i
    dsimp [t] at ht
    dsimp [d] at hL
    omega
  have hT : p ∈ T := Finset.mem_Ico.mpr ⟨le_rfl,hpq⟩
  let v := ∑ i ∈ T, b i
  have hv : 0 < v := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨p,hT,by have := hpos p hT; dsimp [b]; omega⟩
  let m := B f (j+1)
  let F := major f (2*m)
  have hcard : T.card ≤ d := by change (Finset.Ico p q).card ≤ d; rw [Nat.card_Ico]; omega
  have hsum : v ≤ d * F := by
    calc
      v ≤ ∑ _i ∈ T, F := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have hineq := ha.monotone (show i ≤ n by omega)
        have hf : f n ≤ F := le_major (show n ≤ 2 * B f (j+1) by omega)
        dsimp [b]
        omega
      _ = T.card * F := by simp
      _ ≤ d * F := Nat.mul_le_mul_right _ hcard
  have hdm : d ≤ m := (bmono f).monotone (Nat.le_succ j)
  have hb : u+v < B f (j+2) := by
    change u+v < m * (4*F+2)
    have hdF := Nat.mul_le_mul_right F hdm
    have hum : u < m := lt_of_lt_of_le (hu.trans_le hm) hdm
    nlinarith
  refine ⟨T,v,⟨p,hT⟩,?_,?_,?_⟩
  · intro i hi
    have hl := (Finset.mem_Ico.mp hi).1
    dsimp [t] at ht
    dsimp [d] at hL
    omega
  · dsimp [v]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    exact (Int.toNat_of_nonneg (hpos i hi).le).symm
  · intro w hw
    exact extend_depth f (hw.trans_lt hu) hv hd (by omega)

theorem block_sequence (f : ℕ → ℕ) {a : ℕ → ℤ} (ha : StrictMono a)
    (hg : {n | a n < (f n : ℤ)}.Infinite) :
    ∃ (I : ℕ → Finset ℕ) (V : ℕ → ℕ),
      (∀ n, (I n).Nonempty ∧ (∑ i ∈ I n, a i) = (V n : ℤ)) ∧
      (∀ i j, i < j → ∀ x ∈ I i, ∀ y ∈ I j, x < y) ∧
      ∀ S : Finset ℕ, depth f (∑ i ∈ S, V i) = S.card := by
  classical
  choose T v hn hi he hr using packet f ha hg
  let st (n : ℕ) : ℕ × ℕ := Nat.rec (0,0) (fun _ s =>
    (s.1 + v s.1 s.2, max s.2 ((T s.1 s.2).sup id))) n
  let I (n : ℕ) := T (st n).1 (st n).2
  let V (n : ℕ) := v (st n).1 (st n).2
  have valstep (n : ℕ) : (st (n+1)).1 = (st n).1 + V n := rfl
  have indexstep (n : ℕ) : (st (n+1)).2 = max (st n).2 ((I n).sup id) := rfl
  have mono : Monotone (fun n => (st n).2) := monotone_nat_of_le_succ
    (fun n => (indexstep n).symm ▸ le_max_left _ _)
  refine ⟨I,V,fun n => ⟨hn _ _,he _ _⟩,?_,?_⟩
  · intro i j hij x hx y hy
    have h1 : x ≤ (I i).sup id := Finset.le_sup (f := id) hx
    have h2 : (I i).sup id ≤ (st (i+1)).2 := (indexstep i).symm ▸ le_max_right _ _
    exact ((h1.trans h2).trans (mono hij)).trans_lt (hi _ _ y hy)
  · have claim (n : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.range n) :
        (∑ i ∈ S, V i) ≤ (st n).1 ∧ depth f (∑ i ∈ S, V i) = S.card := by
      induction n generalizing S with
      | zero =>
        have hempty : S = ∅ := by simpa using hs
        subst S
        simp [st, depth]
      | succ n ih =>
        by_cases hmem : n ∈ S
        · have he' : S.erase n ⊆ Finset.range n := by
            intro i h
            obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
            have := Finset.mem_range.mp (hs hm)
            exact Finset.mem_range.mpr (by omega)
          obtain ⟨hbound,hscore⟩ := ih _ he'
          have hsume := Finset.sum_erase_add S V hmem
          have hcard := Finset.card_erase_add_one hmem
          rw [← hsume, valstep]
          refine ⟨Nat.add_le_add_right hbound _,?_⟩
          have hh := hr (st n).1 (st n).2 _ hbound
          change depth f ((∑ i ∈ S.erase n, V i) + V n) = 1 + depth f (∑ i ∈ S.erase n, V i) at hh
          omega
        · have hs' : S ⊆ Finset.range n := by
            intro i h
            have hlt := Finset.mem_range.mp (hs h)
            have hne : i ≠ n := fun heq => hmem (heq ▸ h)
            exact Finset.mem_range.mpr (by omega)
          obtain ⟨hb,hd⟩ := ih _ hs'
          rw [valstep]
          exact ⟨by omega, hd⟩
    intro S
    apply (claim (S.sup id + 1) S ?_).2
    intro i hi'
    have hh : i ≤ S.sup id := Finset.le_sup (f := id) hi'
    exact Finset.mem_range.mpr (by omega)

theorem block_colouring (f : ℕ → ℕ) :
    ∃ D : ℤ → ℕ, ∀ (a : ℕ → ℤ), StrictMono a →
      {n | a n < (f n : ℤ)}.Infinite →
      ∃ I : ℕ → Finset ℕ, (∀ i, (I i).Nonempty) ∧
        (∀ i j, i < j → ∀ x ∈ I i, ∀ y ∈ I j, x < y) ∧
        ∀ S : Finset ℕ, D (∑ i ∈ S, ∑ j ∈ I i, a j) = S.card := by
  refine ⟨fun z => depth f z.toNat, ?_⟩
  intro a ha hg
  obtain ⟨I,V,hI,hsep,hr⟩ := block_sequence f ha hg
  refine ⟨I,fun i => (hI i).1,hsep,?_⟩
  intro S
  have hh : (∑ i ∈ S, ∑ j ∈ I i, a j) = ((∑ i ∈ S, V i : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl (fun i _ => (hI i).2)
  change depth f (∑ i ∈ S, ∑ j ∈ I i, a j).toNat = S.card
  rw [hh, Int.toNat_natCast]
  exact hr S

theorem result : type_of% @Erdos948.erdos_948 := by
  classical
  rintro ⟨f,k,hk,hall⟩
  let col (z : ℤ) : Fin k := ⟨depth f z.toNat % k, Nat.mod_lt _ hk⟩
  obtain ⟨a,ha,hg,c,hc⟩ := hall col
  obtain ⟨I,V,hI,hsep,hr⟩ := block_sequence f ha hg
  let R := Finset.range (c.val+k)
  let S := R.biUnion I
  have hR : 0 ∈ R := Finset.mem_range.mpr (by omega)
  obtain ⟨x,hx⟩ := (hI 0).1
  have hs : S.Nonempty := ⟨x,Finset.mem_biUnion.mpr ⟨0,hR,hx⟩⟩
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (I i) (I j) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro t hti htj
    rcases lt_or_gt_of_ne hne with h | h
    · exact (lt_irrefl t) (hsep i j h t hti t htj)
    · exact (lt_irrefl t) (hsep j i h t htj t hti)
  have hsum : (∑ i ∈ S, a i) = ((∑ i ∈ R, V i : ℕ) : ℤ) := by
    dsimp [S]
    rw [Finset.sum_biUnion hdis]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => (hI i).2)
  apply hc S hs
  apply Fin.ext
  change depth f (∑ i ∈ S, a i).toNat % k = c.val
  rw [hsum, Int.toNat_natCast,hr]
  simp [R,Nat.mod_eq_of_lt c.isLt]

end Submission
