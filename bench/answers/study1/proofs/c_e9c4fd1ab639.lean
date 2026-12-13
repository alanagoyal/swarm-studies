import FormalConjectures.ErdosProblems.«818»
open scoped Pointwise
open Finset

namespace Birch818

theorem collision_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) :
    ((s ×ˢ s).filter fun p => f p.1 = f p.2).card =
      ∑ b ∈ t, ((s.filter fun a => f a = b).card)^2 := by
  classical
  let d := (s ×ˢ s).filter fun p => f p.1 = f p.2
  have hm : ∀ p ∈ d, f p.1 ∈ t := fun p hp => hf _ (mem_product.mp (mem_filter.mp hp).1).1
  have he : ∀ b, (d.filter fun p => f p.1 = b) =
      ((s.filter fun a => f a = b) ×ˢ (s.filter fun a => f a = b)) := by
    intro b
    ext ⟨a,c⟩
    simp only [d, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hc⟩,he⟩,hb⟩
      exact ⟨⟨ha,hb⟩,hc,he ▸ hb⟩
    · rintro ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨⟨⟨ha,hc⟩,hb.trans hd.symm⟩,hb⟩
  change d.card = _
  calc
    _ = ∑ b ∈ t, (d.filter fun p => f p.1 = b).card := by
      symm
      rw [sum_card_fiberwise_eq_card_filter]
      congr 1
      ext p
      simp only [mem_filter, and_iff_left_iff_imp]
      exact hm p
    _ = _ := by simp_rw [he, card_product, sq]

abbrev GridPoint := ℤ × ℤ
def slope (p : GridPoint) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)
def prodValue (p : GridPoint) : ℤ := p.1 * p.2
private def swapSecond : (GridPoint × GridPoint) ≃ (GridPoint × GridPoint) where
  toFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  invFun p := ((p.1.1,p.2.2),(p.2.1,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_to_slope (A : Finset ℤ) (hA : 0 ∉ A) :
    let G := A ×ˢ A
    ((G ×ˢ G).filter fun p => prodValue p.1 = prodValue p.2).card =
      ((G ×ˢ G).filter fun p => slope p.1 = slope p.2).card := by
  classical
  let G := A ×ˢ A
  let P := (G ×ˢ G).filter fun p => prodValue p.1 = prodValue p.2
  let R := (G ×ˢ G).filter fun p => slope p.1 = slope p.2
  have hn {x : ℤ} (hx : x ∈ A) : (x : ℚ) ≠ 0 := by
    exact_mod_cast (show x ≠ 0 from fun h => hA (h ▸ hx))
  have hg (a b c d : ℤ) :
      ((a,b),(c,d)) ∈ G ×ˢ G ↔ ((a ∈ A ∧ b ∈ A) ∧ c ∈ A ∧ d ∈ A) :=
    by simp only [G, Finset.mem_product]
  have hiff (a b c d : ℤ) : ((a,d),(c,b)) ∈ P ↔ ((a,b),(c,d)) ∈ R := by
    constructor
    · intro hp
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨ha,hd⟩,hc,hb⟩ := (hg a d c b).mp hm
      apply Finset.mem_filter.mpr
      refine ⟨(hg a b c d).mpr ⟨⟨ha,hb⟩,hc,hd⟩, ?_⟩
      change (b : ℚ) / a = (d : ℚ) / c
      change a*d = c*b at he
      apply (div_eq_div_iff (hn ha) (hn hc)).mpr
      exact_mod_cast (show b*c = d*a by nlinarith)
    · intro hr
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hr
      obtain ⟨⟨ha,hb⟩,hc,hd⟩ := (hg a b c d).mp hm
      apply Finset.mem_filter.mpr
      refine ⟨(hg a d c b).mpr ⟨⟨ha,hd⟩,hc,hb⟩, ?_⟩
      change a*d = c*b
      change (b : ℚ) / a = (d : ℚ) / c at he
      have he' : b*c = d*a := by exact_mod_cast (div_eq_div_iff (hn ha) (hn hc)).mp he
      nlinarith
  have hpr : P.map swapSecond.toEmbedding = R := by
    apply Finset.ext
    rintro ⟨⟨a,b⟩,c,d⟩
    constructor
    · intro h
      obtain ⟨⟨⟨x,y⟩,z,w⟩,hp,hq⟩ := mem_map.mp h
      change ((x,w),(z,y)) = ((a,b),(c,d)) at hq
      cases hq
      exact (hiff _ _ _ _).mp hp
    · intro h
      exact mem_map.mpr ⟨((a,d),(c,b)),(hiff _ _ _ _).mpr h,rfl⟩
  change P.card = R.card
  rw [← hpr, card_map]

theorem grid_cauchy (A : Finset ℤ) :
    let G := A ×ˢ A
    A.card^4 ≤ (A*A).card *
      ((G ×ˢ G).filter fun p => prodValue p.1 = prodValue p.2).card := by
  classical
  let G := A ×ˢ A
  let r := fun z : ℤ => (G.filter fun p => prodValue p = z).card
  have hf : ∀ p ∈ G, prodValue p ∈ A*A := by
    intro p hp
    obtain ⟨h,k⟩ := mem_product.mp hp
    exact mem_mul.mpr ⟨p.1,h,p.2,k,rfl⟩
  have hs : ∑ z ∈ A*A, r z = G.card := by
    dsimp [r]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext p
    simp only [mem_filter, and_iff_left_iff_imp]
    exact hf p
  have hcs := sum_mul_sq_le_sq_mul_sq (A*A) (fun _ => (1:ℕ)) r
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hs, G, card_product] at hcs
  change A.card^4 ≤ _ * _
  rw [collision_card G (A*A) prodValue hf]
  change A.card^4 ≤ _ * ∑ z ∈ A*A, r z ^ 2
  calc
    _ = (A.card * A.card)^2 := by ring
    _ ≤ _ := by simpa using hcs

theorem slope_energy_bound (A : Finset ℤ) (hA : 0 ∉ A) :
    let G := A ×ˢ A
    A.card^4 ≤ (A*A).card *
      ∑ s ∈ G.image slope, ((G.filter fun p => slope p = s).card)^2 := by
  classical
  let G := A ×ˢ A
  calc
    _ ≤ _ := grid_cauchy A
    _ = _ := by
      rw [prod_to_slope A hA, collision_card G (G.image slope) slope (fun x hx => mem_image_of_mem _ hx)]

end Birch818

namespace OakSol

def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / p.1

def L (P : Finset ℤ) (q : ℚ) : Finset (ℤ × ℤ) := (P ×ˢ P).filter (fun p => slope p = q)

def R (P : Finset ℤ) : Finset ℚ := (P ×ˢ P).image slope

lemma mem_L {P : Finset ℤ} {q : ℚ} {p : ℤ × ℤ} :
    p ∈ L P q ↔ (p.1 ∈ P ∧ p.2 ∈ P) ∧ slope p = q := by
  simp [L, mem_filter, mem_product]

lemma slope_eq_iff {p : ℤ × ℤ} (h : 0 < p.1) (q : ℚ) :
    slope p = q ↔ (p.2 : ℚ) = q * p.1 := by
  have : (p.1 : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  unfold slope
  rw [div_eq_iff this]

lemma card_L_le (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) (q : ℚ) : (L P q).card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun p => p.1)
  · intro p hp
    rw [mem_coe, mem_L] at hp
    exact hp.1.1
  · intro p hp p' hp' h
    rw [mem_coe, mem_L] at hp hp'
    simp only at h
    have hpos := hP _ hp.1.1
    have hpos' : 0 < p'.1 := by rw [← h]; exact hpos
    rw [slope_eq_iff hpos] at hp
    rw [slope_eq_iff hpos'] at hp'
    have : (p.2 : ℚ) = p'.2 := by rw [hp.2, hp'.2, h]
    exact Prod.ext h (by exact_mod_cast this)

lemma add_injOn (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) {q q' : ℚ} (hq : q ≠ q') :
    Set.InjOn (fun x : (ℤ × ℤ) × (ℤ × ℤ) => x.1 + x.2) ↑(L P q ×ˢ L P q') := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [mem_coe, mem_product, mem_L] at hab hcd
  obtain ⟨⟨⟨ha1, -⟩, ha⟩, ⟨⟨hb1, -⟩, hb⟩⟩ := hab
  obtain ⟨⟨⟨hc1, -⟩, hc⟩, ⟨⟨hd1, -⟩, hd⟩⟩ := hcd
  rw [slope_eq_iff (hP _ ha1)] at ha
  rw [slope_eq_iff (hP _ hb1)] at hb
  rw [slope_eq_iff (hP _ hc1)] at hc
  rw [slope_eq_iff (hP _ hd1)] at hd
  simp only at h
  have h1 : a.1 + b.1 = c.1 + d.1 := by
    have := congrArg Prod.fst h; simpa using this
  have h2 : a.2 + b.2 = c.2 + d.2 := by
    have := congrArg Prod.snd h; simpa using this
  have h1q : (a.1 : ℚ) + b.1 = c.1 + d.1 := by exact_mod_cast h1
  have h2q : (a.2 : ℚ) + b.2 = c.2 + d.2 := by exact_mod_cast h2
  have key : (q - q') * ((a.1 : ℚ) - c.1) = 0 := by
    linear_combination h2q - ha - hb + hc + hd - q' * h1q
  rcases mul_eq_zero.mp key with k | k
  · exact absurd (sub_eq_zero.mp k) hq
  have e1 : (a.1 : ℚ) = c.1 := sub_eq_zero.mp k
  have e2 : (a.2 : ℚ) = c.2 := by rw [ha, hc, e1]
  have eac : a = c := Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  subst eac
  have ebd : b = d := add_left_cancel h
  subst ebd
  rfl

lemma slope_add_mem (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) {q q' : ℚ} (hlt : q < q')
    {a b : ℤ × ℤ} (ha : a ∈ L P q) (hb : b ∈ L P q') :
    q < slope (a + b) ∧ slope (a + b) < q' := by
  rw [mem_L] at ha hb
  obtain ⟨⟨ha1, -⟩, ha⟩ := ha
  obtain ⟨⟨hb1, -⟩, hb⟩ := hb
  have pa := hP _ ha1
  have pb := hP _ hb1
  rw [slope_eq_iff pa] at ha
  rw [slope_eq_iff pb] at hb
  have pa' : (0:ℚ) < a.1 := by exact_mod_cast pa
  have pb' : (0:ℚ) < b.1 := by exact_mod_cast pb
  have hs : (0:ℚ) < ((a+b).1 : ℚ) := by simp only [Prod.fst_add]; push_cast; linarith
  unfold slope
  rw [lt_div_iff₀ hs, div_lt_iff₀ hs]
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  rw [ha, hb]
  constructor <;> nlinarith

lemma levelset_bound (P : Finset ℤ) (hP : ∀ x ∈ P, 0 < x) (t : ℕ) :
    (((R P).filter (fun q => t < (L P q).card)).card - 1) * (t+1)^2 ≤ (P + P).card ^ 2 := by
  set S := (R P).filter (fun q => t < (L P q).card) with hS
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  set M := S.max' hne
  set S' := S.erase M
  let succ : ℚ → ℚ := fun q => if h : (S.filter (fun s => q < s)).Nonempty then
    (S.filter (fun s => q < s)).min' h else q
  have succ_spec : ∀ q ∈ S', succ q ∈ S ∧ q < succ q ∧ ∀ s ∈ S, q < s → succ q ≤ s := by
    intro q hq
    have hqS : q ∈ S := mem_of_mem_erase hq
    have hqM : q ≠ M := ne_of_mem_erase hq
    have hlt : q < M := lt_of_le_of_ne (S.le_max' q hqS) hqM
    have hn : (S.filter (fun s => q < s)).Nonempty := ⟨M, mem_filter.mpr ⟨S.max'_mem hne, hlt⟩⟩
    have e : succ q = (S.filter (fun s => q < s)).min' hn := by simp only [succ, dif_pos hn]
    have hm := (S.filter (fun s => q < s)).min'_mem hn
    rw [mem_filter] at hm
    refine ⟨by rw [e]; exact hm.1, by rw [e]; exact hm.2, ?_⟩
    intro s hs hqs
    rw [e]
    exact min'_le _ _ (mem_filter.mpr ⟨hs, hqs⟩)
  let T : ℚ → Finset (ℤ × ℤ) := fun q =>
    ((L P q) ×ˢ (L P (succ q))).image (fun x => x.1 + x.2)
  have hTcard : ∀ q ∈ S', (t+1)^2 ≤ (T q).card := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := succ_spec q hq
    have hqS : q ∈ S := mem_of_mem_erase hq
    simp only [T]
    rw [card_image_of_injOn (add_injOn P hP (ne_of_lt h2)), card_product]
    have c1 := (mem_filter.mp hqS).2
    have c2 := (mem_filter.mp h1).2
    rw [sq]
    exact Nat.mul_le_mul c1 c2
  have hTsub : S'.biUnion T ⊆ (P + P) ×ˢ (P + P) := by
    intro x hx
    rw [mem_biUnion] at hx
    obtain ⟨q, -, hx⟩ := hx
    simp only [T] at hx
    rw [mem_image] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
    rw [mem_product, mem_L, mem_L] at hab
    rw [mem_product]
    exact ⟨mem_add.mpr ⟨a.1, hab.1.1.1, b.1, hab.2.1.1, rfl⟩,
      mem_add.mpr ⟨a.2, hab.1.1.2, b.2, hab.2.1.2, rfl⟩⟩
  have key : ∀ q1 ∈ S', ∀ q2 ∈ S', q1 < q2 → ∀ x ∈ T q1, x ∉ T q2 := by
    intro q1 h1 q2 h2 hlt x hx1 hx2
    obtain ⟨hs1, hl1, hm1⟩ := succ_spec q1 h1
    obtain ⟨hs2, hl2, -⟩ := succ_spec q2 h2
    have hle : succ q1 ≤ q2 := hm1 q2 (mem_of_mem_erase h2) hlt
    simp only [T] at hx1 hx2
    rw [mem_image] at hx1 hx2
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx1
    obtain ⟨⟨c, d⟩, hcd, e⟩ := hx2
    rw [mem_product] at hab hcd
    have i1 := slope_add_mem P hP hl1 hab.1 hab.2
    have i2 := slope_add_mem P hP hl2 hcd.1 hcd.2
    simp only at e
    rw [e] at i2
    linarith [i1.2, i2.1]
  have hdisj : (S' : Set ℚ).PairwiseDisjoint T := by
    intro q1 h1 q2 h2 hne
    rw [Function.onFun, disjoint_left]
    rcases lt_or_gt_of_ne hne with h | h
    · exact fun x hx => key q1 h1 q2 h2 h x hx
    · exact fun x hx hx' => key q2 h2 q1 h1 h x hx' hx
  have hcard := card_biUnion hdisj
  have h1 : S'.card * (t+1)^2 ≤ (S'.biUnion T).card := by
    rw [hcard, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hTcard
  have h2 := card_le_card hTsub
  rw [card_product, ← sq] at h2
  have h3 : S'.card = S.card - 1 := card_erase_of_mem (S.max'_mem hne)
  rw [← h3]
  exact h1.trans h2

end OakSol
namespace Maple818

theorem energy_of_dyadic_packing {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (r : ι → ℕ) (n s : ℕ) (hn : 0 < n)
    (hns : n ≤ s) (hr : ∀ i ∈ T, r i ≤ n)
    (hpack : ∀ j ≤ Nat.log 2 n,
      ((T.filter (fun i => Nat.log 2 (r i) = j)).card - 1) * (2^j)^2 ≤ s^2) :
    ∑ i ∈ T, (r i)^2 ≤ (Nat.log 2 n + 1) * (8 * s^2) := by
  classical
  let J := Finset.range (Nat.log 2 n + 1)
  have hjmem (i : ι) (hi : i ∈ T) : Nat.log 2 (r i) ∈ J :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hr i hi)))
  have hfib (j : ℕ) (hj : j ∈ J) :
      ∑ i ∈ T.filter (fun i => Nat.log 2 (r i) = j), (r i)^2 ≤ 8*s^2 := by
    have hj' : j ≤ Nat.log 2 n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let F := T.filter (fun i => Nat.log 2 (r i) = j)
    have hpow : 2^j ≤ s := calc
      2^j ≤ 2^(Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hj'
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      _ ≤ s := hns
    have hone : (2^j)^2 ≤ s^2 := Nat.pow_le_pow_left hpow 2
    have hcnt : F.card ≤ (F.card - 1) + 1 := by omega
    have hpack' : (F.card - 1) * (2^j)^2 ≤ s^2 := hpack j hj'
    have htotal : F.card * (2^j)^2 ≤ 2*s^2 := calc
      _ ≤ (F.card - 1 + 1) * (2^j)^2 := Nat.mul_le_mul_right _ hcnt
      _ ≤ 2*s^2 := by rw [Nat.add_mul, one_mul]; omega
    change ∑ i ∈ F, (r i)^2 ≤ 8*s^2
    calc
      _ ≤ ∑ _i ∈ F, (2^j * 2)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r i)
        have hij : Nat.log 2 (r i) = j := (Finset.mem_filter.mp hi).2
        rw [hij, pow_succ] at h
        exact Nat.pow_le_pow_left h.le 2
      _ = 4 * (F.card * (2^j)^2) := by simp <;> ring
      _ ≤ 8*s^2 := by omega
  calc
    _ = ∑ j ∈ J, ∑ i ∈ T.filter (fun i => Nat.log 2 (r i) = j), (r i)^2 :=
      (Finset.sum_fiberwise_of_maps_to hjmem _).symm
    _ ≤ ∑ _j ∈ J, 8*s^2 := Finset.sum_le_sum hfib
    _ = _ := by simp [J]

/-- Consecutive slope pairs give disjoint sets of at least b² distinct sums. -/
theorem packing_of_cells {α : Type*} [DecidableEq α] (U : Finset α)
    (k b : ℕ) (cells : ℕ → Finset α)
    (hsize : ∀ i ∈ Finset.range (k-1), b^2 ≤ (cells i).card)
    (hsub : ∀ i ∈ Finset.range (k-1), cells i ⊆ U)
    (hdis : ∀ i ∈ Finset.range (k-1), ∀ j ∈ Finset.range (k-1),
      i ≠ j → Disjoint (cells i) (cells j)) :
    (k-1) * b^2 ≤ U.card := by
  calc
    _ = ∑ _i ∈ Finset.range (k-1), b^2 := by simp
    _ ≤ ∑ i ∈ Finset.range (k-1), (cells i).card := Finset.sum_le_sum hsize
    _ = ((Finset.range (k-1)).biUnion cells).card :=
      (Finset.card_biUnion hdis).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

end Maple818

namespace Birch818
open OakSol


private theorem energy_aux (A : Finset ℤ) (hp : ∀ x ∈ A, 0 < x)
    (hne : A.Nonempty) (hc : A.card ≤ (A+A).card) :
    ∑ q ∈ R A, (L A q).card^2 ≤ (Nat.log 2 A.card + 1) * (8 * (A+A).card^2) := by
  classical
  let r := fun q => (L A q).card
  apply Maple818.energy_of_dyadic_packing (R A) r A.card (A+A).card
    (Finset.card_pos.mpr hne) hc (fun q _ => card_L_le A hp q)
  intro j _
  have hj : 0 < (2:ℕ)^j := pow_pos (by decide) j
  let t := 2^j - 1
  have ht : t+1 = 2^j := by dsimp [t]; omega
  have hb := levelset_bound A hp t
  rw [ht] at hb
  apply le_trans _ hb
  apply Nat.mul_le_mul_right
  apply Nat.sub_le_sub_right
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hjq⟩ := mem_filter.mp hq
  apply mem_filter.mpr ⟨hq, ?_⟩
  obtain ⟨p, hpg, hs⟩ := mem_image.mp hq
  have hpq : p ∈ L A q := mem_filter.mpr ⟨hpg,hs⟩
  have hpq' : 0 < r q := Finset.card_pos.mpr ⟨p,hpq⟩
  have hh := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpq')
  change Nat.log 2 (r q) = j at hjq
  rw [hjq] at hh
  change t < r q
  omega

theorem positive_bound (A : Finset ℤ) (hp : ∀ x ∈ A, 0 < x) (hne : A.Nonempty) :
    A.card^4 ≤ (A*A).card * ((Nat.log 2 A.card + 1) * (8 * (A+A).card^2)) := by
  classical
  let r := fun q => (L A q).card
  have hz : 0 ∉ A := fun h => (lt_irrefl 0) (hp 0 h)
  have hc : A.card ≤ (A+A).card := by
    obtain ⟨a, ha⟩ := hne
    apply Finset.card_le_card_of_injOn (fun x => a+x)
    · intro b hb
      exact mem_add.mpr ⟨a,ha,b,hb,rfl⟩
    · intro x _ y _ h
      exact add_left_cancel h
  have hh := energy_aux A hp hne hc
  exact (slope_energy_bound A hz).trans (Nat.mul_le_mul_left _ hh)

end Birch818
namespace MapleTransfer

theorem positive_piece (A : Finset ℤ) (hn : 2 ≤ A.card) :
    ∃ B : Finset ℤ, (∀ b ∈ B, 0 < b) ∧ A.card ≤ 3 * B.card ∧ B.card ≤ A.card ∧
    (B+B).card ≤ (A+A).card ∧ (B*B).card ≤ (A*A).card := by
  classical
  let P := A.filter (fun x => 0 < x)
  let N := A.filter (fun x => x < 0)
  have hp : P ⊆ A := filter_subset _ _
  have hneg : N ⊆ A := filter_subset _ _
  have hc : A ⊆ (P ∪ N) ∪ {0} := by
    intro x hx
    simp only [mem_union, mem_singleton]
    rcases lt_trichotomy x 0 with h|h|h
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx,h⟩))
    · exact Or.inr h
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx,h⟩))
  have hcalc := (card_le_card hc).trans (card_union_le _ _)
  have hcalc' := card_union_le P N
  simp only [card_singleton] at hcalc
  by_cases h : N.card ≤ P.card
  · exact ⟨P, fun b hb => (mem_filter.mp hb).2, by omega, card_le_card hp,
      card_le_card (Finset.add_subset_add hp hp), card_le_card (Finset.mul_subset_mul hp hp)⟩
  · refine ⟨-N, ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      have hm : -b ∈ N := by simpa using hb
      have := (mem_filter.mp hm).2
      omega
    · rw [card_neg]; omega
    · simpa using card_le_card hneg
    · apply Finset.card_le_card_of_injOn (fun b => -b)
      · intro b hb
        obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hb
        have hx' : -x ∈ N := by simpa using hx
        have hy' : -y ∈ N := by simpa using hy
        exact Finset.mem_add.mpr ⟨-x,hneg hx',-y,hneg hy',by ring⟩
      · intro _ _ _ _ h; exact neg_injective h
    · apply Finset.card_le_card
      intro b hb
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hb
      have hx' : -x ∈ N := by simpa using hx
      have hy' : -y ∈ N := by simpa using hy
      exact Finset.mem_mul.mpr ⟨-x,hneg hx',-y,hneg hy',by ring⟩

end MapleTransfer

namespace BirchFinish
open Finset
open scoped Pointwise
private theorem log_bound {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log n := by
  have h2n : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2n
  have hp : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have h3 := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h3
  linarith

theorem finish (D : ℕ) (hD : 0 < D)
    (h : ∀ A : Finset ℤ, 2 ≤ A.card → A.card^4 ≤
      D * (A*A).card * (Nat.log 2 A.card + 1) * (A+A).card^2) :
    type_of% @Erdos818.erdos_818 := by
  intro K hK
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  refine ⟨1, by norm_num, Real.log 2 / (2 * D * K^2), by positivity, ?_⟩
  intro A hn hsum
  let n : ℝ := A.card
  let p : ℝ := (A*A).card
  let s : ℝ := (A+A).card
  let t : ℝ := (Nat.log 2 A.card : ℕ)
  have h2n : (2:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog' : (t+1) * Real.log 2 ≤ 2 * Real.log n := log_bound hn
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have h1 : n^4 ≤ D * p * (t+1) * s^2 := by
    dsimp only [n,p,t,s]
    exact_mod_cast h A hn
  have h2 : s^2 ≤ (K*n)^2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
  have h3 : n^4 * Real.log 2 ≤ (2 * D * K^2 * p * Real.log n) * n^2 := calc
    _ ≤ (D * p * (t+1) * (K*n)^2) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hl2.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (D * p * (K*n)^2) * ((t+1)*Real.log 2) := by ring
    _ ≤ (D * p * (K*n)^2) * (2*Real.log n) :=
      mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = _ := by ring
  have hnpos : 0 < n := by linarith
  have h4 : (Real.log 2 * n^2) * n^2 ≤ (2 * D * K^2 * p * Real.log n) * n^2 := by
    convert h3 using 1 <;> ring
  have h5 : Real.log 2 * n^2 ≤ 2 * D * K^2 * p * Real.log n := by
    first
    | exact (mul_le_mul_iff_left₀ (show 0 < n^2 by positivity)).mp h4
    | exact (mul_le_mul_iff_right₀ (show 0 < n^2 by positivity)).mp h4
    | exact le_of_mul_le_mul_right h4 (show 0 < n^2 by positivity)
  rw [Real.rpow_one]
  change Real.log 2 / (2 * D * K^2) * n^2 / Real.log n ≤ p
  apply (div_le_iff₀ hlog).mpr
  calc
    _ = (Real.log 2 * n^2) / (2 * D * K^2) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by linarith only [h5])

end BirchFinish

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  apply BirchFinish.finish 648 (by decide)
  intro A hn
  obtain ⟨B, hp, h3, hba, hs, hm⟩ := MapleTransfer.positive_piece A hn
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  have h := Birch818.positive_bound B hp hne
  have hlog : Nat.log 2 B.card + 1 ≤ Nat.log 2 A.card + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hba) 1
  calc
    A.card^4 ≤ (3*B.card)^4 := Nat.pow_le_pow_left h3 _
    _ = 81 * B.card^4 := by ring
    _ ≤ 81 * ((B*B).card * ((Nat.log 2 B.card + 1) * (8 * (B+B).card^2))) :=
      Nat.mul_le_mul_left _ h
    _ ≤ 81 * ((A*A).card * ((Nat.log 2 A.card + 1) * (8 * (A+A).card^2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (Nat.mul_le_mul hlog
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))))
    _ = _ := by ring
