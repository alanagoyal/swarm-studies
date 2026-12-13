import FormalConjectures.ErdosProblems.«818»
/-! A sum-product bound via slope classes. -/
open Finset
open scoped Pointwise
namespace Solution
set_option maxHeartbeats 1000000
abbrev Pt := ℤ × ℤ
def sl (p : Pt) : ℚ := p.2 / (p.1 : ℚ)
def pr (p : Pt) := p.1 * p.2
def line (A : Finset ℤ) (r : ℚ) := (A ×ˢ A).filter (fun p => sl p = r)

variable {A : Finset ℤ} {p q : Pt} {r t : ℚ}

lemma coords (ha : ∀ a ∈ A, 0 < a) (hp : p ∈ line A r) :
    0 < (p.1 : ℚ) ∧ (p.2 : ℚ) = r * p.1 := by
  obtain ⟨h,e⟩ := mem_filter.mp hp
  have x : 0 < (p.1 : ℚ) := by exact_mod_cast ha _ (mem_product.mp h).1
  exact ⟨x, (div_eq_iff x.ne').mp e⟩

lemma between_sl (ha : ∀ a ∈ A, 0 < a) (hp : p ∈ line A r)
    (hq : q ∈ line A t) (h : r < t) : r < sl (p+q) ∧ sl (p+q) < t := by
  obtain ⟨x,e⟩ := coords ha hp
  obtain ⟨y,f⟩ := coords ha hq
  simp only [sl, Prod.fst_add, Prod.snd_add, Int.cast_add, e, f]
  rw [lt_div_iff₀ (add_pos x y), div_lt_iff₀ (add_pos x y)]
  constructor
  · linarith [mul_lt_mul_of_pos_right h y]
  · linarith [mul_lt_mul_of_pos_right h x]

lemma sum_inj (ha : ∀ a ∈ A, 0 < a) (h : r < t) :
    Set.InjOn (fun z : Pt × Pt => z.1 + z.2)
      ↑(line A r ×ˢ line A t) := by
  rintro ⟨p,q⟩ hz ⟨u,v⟩ hw he
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  obtain ⟨hu,hv⟩ := mem_product.mp hw
  change p + q = u + v at he
  have hx : (p.1 : ℚ) + q.1 = (u.1 : ℚ) + v.1 := by
    exact_mod_cast (show p.1 + q.1 = u.1 + v.1 from congrArg Prod.fst he)
  have hy : (p.2 : ℚ) + q.2 = (u.2 : ℚ) + v.2 := by
    exact_mod_cast (show p.2 + q.2 = u.2 + v.2 from congrArg Prod.snd he)
  rw [(coords ha hp).2, (coords ha hq).2, (coords ha hu).2, (coords ha hv).2] at hy
  have heq : (p.1 : ℚ) = u.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
    linear_combination hy - t * hx
  have ep : p = u := by
    apply Prod.ext
    · exact_mod_cast heq
    · have ey : (p.2 : ℚ) = u.2 := by rw [(coords ha hp).2, (coords ha hu).2, heq]
      exact_mod_cast ey
  subst u
  exact Prod.ext rfl (add_left_cancel he)

lemma line_le (ha : ∀ a ∈ A, 0 < a) (s : ℚ) : (line A s).card ≤ A.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq h
    change p.1 = q.1 at h
    apply Prod.ext h
    have ey : (p.2 : ℚ) = q.2 := by rw [(coords ha hp).2, (coords ha hq).2, h]
    exact_mod_cast ey

def sector (A : Finset ℤ) (T : Finset ℚ) (s : ℚ) :=
  ((A + A) ×ˢ (A + A)).filter fun p =>
    s < sl p ∧ ∀ u ∈ T, s < u → sl p < u

lemma sector_le (A : Finset ℤ) (T S : Finset ℚ) (hs : S ⊆ T) :
    ∑ s ∈ S, (sector A T s).card ≤ (A + A).card ^ 2 := by
  have hd : (↑S : Set ℚ).PairwiseDisjoint (sector A T) := by
    intro a ha b hb hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
    obtain ⟨h3,h4⟩ := (mem_filter.mp hq).2
    rcases hn.lt_or_gt with h | h
    · exact (h2 b (hs hb) h).not_ge h3.le
    · exact (h4 a (hs ha) h).not_ge h1.le
  rw [← card_biUnion hd, sq, ← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp h).1

lemma consecutive (ha : ∀ a ∈ A, 0 < a) (T : Finset ℚ)
    (hne : (T.filter (fun u => r < u)).Nonempty) :
    ∃ t ∈ T, (line A r).card * (line A t).card ≤ (sector A T r).card := by
  let U := T.filter (fun u => r < u)
  let t := U.min' hne
  obtain ⟨ht,hlt⟩ := mem_filter.mp (U.min'_mem hne)
  refine ⟨t,ht,?_⟩
  rw [← card_product]
  refine card_le_card_of_injOn (fun z : Pt × Pt => z.1 + z.2) ?_ (sum_inj ha hlt)
  rintro ⟨p,q⟩ hz
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  obtain ⟨h1,h2⟩ := between_sl ha hp hq hlt
  obtain ⟨hp1,hp2⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hq1,hq2⟩ := mem_product.mp (mem_filter.mp hq).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨add_mem_add hp1 hq1, add_mem_add hp2 hq2⟩,
    h1, fun u hu hru => ?_⟩
  exact h2.trans_le (U.min'_le u (mem_filter.mpr ⟨hu,hru⟩))

lemma bucket (ha : ∀ a ∈ A, 0 < a) (T : Finset ℚ) (i : ℕ)
    (hi : ∀ r ∈ T, Nat.log 2 (line A r).card = i)
    (hn : ∀ r ∈ T, (line A r).card ≠ 0) :
    ∑ r ∈ T, (line A r).card ^ 2 ≤ 2 * (A + A).card ^ 2 + A.card ^ 2 := by
  rcases T.eq_empty_or_nonempty with e | h
  · simp [e]
  let m := T.max' h
  have hm : m ∈ T := T.max'_mem h
  rw [← sum_erase_add T (fun r => (line A r).card ^ 2) hm]
  refine Nat.add_le_add ?_ (Nat.pow_le_pow_left (line_le ha m) _)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (sector_le A T (T.erase m) (erase_subset _ _)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨hne,hr'⟩ := mem_erase.mp hr
  have hrm : r < m := lt_of_le_of_ne (T.le_max' r hr') hne
  obtain ⟨t,ht,hs⟩ := consecutive ha T
    (show (T.filter (fun u => r < u)).Nonempty from ⟨m,mem_filter.mpr ⟨hm,hrm⟩⟩)
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (line A r).card
  have b := Nat.pow_log_le_self 2 (hn t ht)
  rw [hi r hr', pow_succ] at a
  rw [hi t ht] at b
  calc
    _ = (line A r).card * (line A r).card := sq _
    _ ≤ (line A r).card * ((line A t).card * 2) :=
      Nat.mul_le_mul_left _ (a.le.trans (Nat.mul_le_mul_right _ b))
    _ = 2 * ((line A r).card * (line A t).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

def collisions {β : Type} [DecidableEq β] (P : Finset Pt) (f : Pt → β) :=
  (P ×ˢ P).filter fun z => f z.1 = f z.2

lemma count_energy {β : Type} [DecidableEq β] (P : Finset Pt) (f : Pt → β)
    (T : Finset β) (h : ∀ x ∈ P, f x ∈ T) :
    ∑ b ∈ T, (P.filter (fun x => f x = b)).card ^ 2 = (collisions P f).card := by
  have H := sum_card_fiberwise_eq_card_filter (collisions P f) T (fun z => f z.2)
  rw [filter_eq_self.mpr (by
    intro z hz
    exact h _ (mem_product.mp (mem_filter.mp hz).1).2)] at H
  rw [← H]
  apply sum_congr rfl
  intro b _
  rw [sq, ← card_product]
  apply congrArg Finset.card
  ext z
  simp only [collisions, mem_product, mem_filter]
  grind

def flipPair (z : Pt × Pt) : Pt × Pt := ((z.1.1,z.2.1),(z.2.2,z.1.2))

lemma convert_collision (ha : ∀ a ∈ A, 0 < a) :
    (collisions (A ×ˢ A) pr).card ≤ (collisions (A ×ˢ A) sl).card := by
  apply card_le_card_of_injOn flipPair
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hz
    change ((a,b),(c,d)) ∈ collisions (A ×ˢ A) pr at hz
    change flipPair ((a,b),(c,d)) ∈ collisions (A ×ˢ A) sl
    obtain ⟨hm,e⟩ := mem_filter.mp hz
    obtain ⟨hab,hcd⟩ := mem_product.mp hm
    have ha' : a ∈ A := (mem_product.mp hab).1
    have hb : b ∈ A := (mem_product.mp hab).2
    have hc : c ∈ A := (mem_product.mp hcd).1
    have hd : d ∈ A := (mem_product.mp hcd).2
    change a * b = c * d at e
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨ha',hc⟩,mem_product.mpr ⟨hd,hb⟩⟩, ?_⟩
    change (c : ℚ) / a = (b : ℚ) / d
    have u : (a : ℚ) ≠ 0 := by exact_mod_cast (ha _ ha').ne'
    have v : (d : ℚ) ≠ 0 := by exact_mod_cast (ha _ hd).ne'
    rw [div_eq_div_iff u v, mul_comm (b : ℚ)]
    exact_mod_cast e.symm
  · intro z _ w _ h
    exact congrArg (fun y : Pt × Pt => ((y.1.1,y.2.2),(y.1.2,y.2.1))) h

lemma lower (ha : ∀ a ∈ A, 0 < a) :
    A.card ^ 4 ≤ (A * A).card *
      ∑ s ∈ (A ×ˢ A).image sl, (line A s).card ^ 2 := by
  let P := A ×ˢ A
  have hp : ∀ x ∈ P, pr x ∈ A * A := fun x hx =>
    mul_mem_mul (mem_product.mp hx).1 (mem_product.mp hx).2
  let g := fun b => (P.filter fun x => pr x = b).card
  have hg : ∑ b ∈ A * A, g b = A.card * A.card := by
    unfold g
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hp, card_product]
  have cs := sum_mul_sq_le_sq_mul_sq (A * A) (fun _ => (1 : ℕ)) g
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hg] at cs
  rw [show A.card ^ 4 = (A.card * A.card) ^ 2 by ring]
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  unfold g line
  rw [count_energy P pr _ hp, count_energy _ sl _ (fun x hx => mem_image_of_mem _ hx)]
  exact convert_collision ha

lemma bound_nat (ha : ∀ a ∈ A, 0 < a) :
    A.card ^ 4 ≤ (A * A).card *
      ((Nat.log 2 A.card + 1) * (2 * (A+A).card ^ 2 + A.card ^ 2)) := by
  let T := (A ×ˢ A).image sl
  let g := fun s => Nat.log 2 (line A s).card
  let I := range (Nat.log 2 A.card + 1)
  have hg : ∀ s ∈ T, g s ∈ I := by
    intro s _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (line_le ha s)))
  have hn : ∀ s ∈ T, (line A s).card ≠ 0 := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    have hp' : p ∈ line A (sl p) := mem_filter.mpr ⟨hp, rfl⟩
    exact (card_pos.mpr ⟨p, hp'⟩).ne'
  refine (lower ha).trans (Nat.mul_le_mul_left _ ?_)
  rw [← sum_fiberwise_of_maps_to hg (fun s => (line A s).card ^ 2)]
  calc
    _ ≤ ∑ _i ∈ I, (2 * (A+A).card ^ 2 + A.card ^ 2) := by
      apply sum_le_sum
      intro i _
      exact bucket ha _ i (fun s hs => (mem_filter.mp hs).2)
        (fun s hs => hn s (mem_filter.mp hs).1)
    _ = _ := by simp [I]

def posPart (A : Finset ℤ) := A.filter fun a => 0 < a

lemma select_pos (h : 2 ≤ A.card) :
    ∃ B : Finset ℤ, (∀ a ∈ B, 0 < a) ∧ A.card ≤ 4 * B.card ∧ B.card ≤ A.card ∧
      (B+B).card ≤ (A+A).card ∧ (B*B).card ≤ (A*A).card := by
  have hsub : A ⊆ insert 0 (posPart A ∪ -(posPart (-A))) := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · apply mem_insert_of_mem
      apply mem_union_right
      exact mem_neg.mpr ⟨-x,mem_filter.mpr ⟨mem_neg.mpr ⟨x,hx,rfl⟩, neg_pos.mpr h⟩,neg_neg _⟩
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  have hsize := (card_le_card hsub).trans (card_insert_le _ _)
  have hu := card_union_le (posPart A) (-(posPart (-A)))
  rw [card_neg] at hu
  by_cases b : A.card ≤ 4 * (posPart A).card
  · refine ⟨posPart A, fun _ ha => (mem_filter.mp ha).2, b, card_filter_le _ _, ?_, ?_⟩
    · apply card_le_card
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      exact add_mem_add (mem_filter.mp hx).1 (mem_filter.mp hy).1
    · apply card_le_card
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      exact mul_mem_mul (mem_filter.mp hx).1 (mem_filter.mp hy).1
  · refine ⟨posPart (-A), fun _ ha => (mem_filter.mp ha).2, by omega,
      (card_filter_le _ _).trans (card_neg A).le, ?_, ?_⟩
    · refine le_trans ?_ (card_neg (A+A)).le
      apply card_le_card
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
      obtain ⟨u,hu',rfl⟩ := mem_neg.mp (mem_filter.mp hx).1
      obtain ⟨v,hv,rfl⟩ := mem_neg.mp (mem_filter.mp hy).1
      exact mem_neg.mpr ⟨u+v,add_mem_add hu' hv,neg_add _ _⟩
    · apply card_le_card
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      obtain ⟨u,hu',rfl⟩ := mem_neg.mp (mem_filter.mp hx).1
      obtain ⟨v,hv,rfl⟩ := mem_neg.mp (mem_filter.mp hy).1
      rw [neg_mul_neg]
      exact mul_mem_mul hu' hv

lemma full_nat (h : 2 ≤ A.card) :
    A.card ^ 4 ≤ 256 * ((A * A).card *
      ((Nat.log 2 A.card + 1) * (2 * (A+A).card ^ 2 + A.card ^ 2))) := by
  obtain ⟨B,hb,hn,hm,hs,hp⟩ := select_pos h
  calc
    _ ≤ (4 * B.card)^4 := Nat.pow_le_pow_left hn _
    _ = 256 * B.card^4 := by ring
    _ ≤ _ := by
      refine Nat.mul_le_mul_left 256 ((bound_nat hb).trans ?_)
      exact Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.add_le_add_right (Nat.log_mono_right hm) 1)
        (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
          (Nat.pow_le_pow_left hm _)))

lemma log_bound (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  linarith [Real.log_le_log (by norm_num) h2]

lemma real_bound {n s p l K : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (he : n^4 ≤ 256 * (p * (l * (2 * s^2 + n^2))))
    (hl : l * Real.log 2 ≤ 2 * Real.log n)
    (hlog : 0 < Real.log n) (hk : s ≤ K * n) :
    Real.log 2 / (512 * (2 * K^2 + 1)) * n^2 / Real.log n ≤ p := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : 2 * s^2 + n^2 ≤ (2 * K^2 + 1) * n^2 := by
    nlinarith [pow_le_pow_left₀ hs hk 2]
  have H : n^4 * Real.log 2 ≤
      256 * (p * ((2 * Real.log n) * ((2 * K^2 + 1) * n^2))) := by
    calc
      _ ≤ (256 * (p * (l * (2 * s^2 + n^2)))) * Real.log 2 :=
        mul_le_mul_of_nonneg_right he h2.le
      _ = 256 * (p * ((l * Real.log 2) * (2 * s^2 + n^2))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hp
        exact mul_le_mul hl hS (by positivity) (by positivity)
  rw [div_le_iff₀ hlog, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
  linarith only [H]

end Solution

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1, by norm_num, Real.log 2 / (512 * (2 * K^2 + 1)), by positivity, ?_⟩
  intro A hA hsum
  rw [Real.rpow_one]
  have hn : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
  have he : (A.card : ℝ)^4 ≤ 256 * (((A*A).card : ℝ) *
      (((Nat.log 2 A.card : ℝ) + 1) * (2 * ((A+A).card : ℝ)^2 + (A.card : ℝ)^2))) := by
    exact_mod_cast Solution.full_nat hA
  exact Solution.real_bound (by linarith) (by positivity) (by positivity) he
    (Solution.log_bound _ hA) (Real.log_pos (by linarith)) hsum
