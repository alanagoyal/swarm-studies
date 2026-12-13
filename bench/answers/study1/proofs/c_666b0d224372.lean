import FormalConjectures.ErdosProblems.«818»

/-! Counting sums from ordered pairs of distinct rays. -/

open scoped Pointwise BigOperators
open Finset
namespace MapleSlopes

noncomputable def ray (A : Finset ℝ) (s : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (A ×ˢ A).filter fun p => p.2 = s*p.1

private theorem on_ray {A : Finset ℝ} {s : ℝ} {p : ℝ × ℝ} (h : p ∈ ray A s) :
    p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 = s*p.1 := by
  classical
  simpa [ray, and_assoc] using h

private theorem between {A : Finset ℝ} (hA : ∀ x ∈ A, 0 < x)
    {s t : ℝ} (hst : s < t) {p q : ℝ × ℝ}
    (hp : p ∈ ray A s) (hq : q ∈ ray A t) :
    s*(p.1+q.1) < p.2+q.2 ∧ p.2+q.2 < t*(p.1+q.1) := by
  obtain ⟨hp₁, _, ep⟩ := on_ray hp
  obtain ⟨hq₁, _, eq⟩ := on_ray hq
  rw [ep, eq]
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr hst) (hA _ hq₁)]
  · nlinarith only [mul_pos (sub_pos.mpr hst) (hA _ hp₁)]

private theorem unique_sum {A : Finset ℝ} {s t : ℝ} (hst : s < t)
    {p q u v : ℝ × ℝ} (hp : p ∈ ray A s) (hq : q ∈ ray A t)
    (hu : u ∈ ray A s) (hv : v ∈ ray A t)
    (ex : p.1+q.1 = u.1+v.1) (ey : p.2+q.2 = u.2+v.2) :
    p = u ∧ q = v := by
  have ep := (on_ray hp).2.2
  have eq := (on_ray hq).2.2
  have eu := (on_ray hu).2.2
  have ev := (on_ray hv).2.2
  rw [ep,eq,eu,ev] at ey
  have hzero : (s-t)*(p.1-u.1) = 0 := by linear_combination ey - t*ex
  have hpu := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hst.ne))
  have hqv : q.1 = v.1 := by linarith
  exact ⟨Prod.ext hpu (by rw [ep,eu,hpu]), Prod.ext hqv (by rw [eq,ev,hqv])⟩

theorem count_edges (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x)
    {m : ℕ} (s t : Fin m → ℝ) (hedge : ∀ i, s i < t i)
    (hsep : ∀ i j, i < j → t i ≤ s j) :
    (∑ i, (ray A (s i)).card * (ray A (t i)).card) ≤ (A+A).card^2 := by
  classical
  let edges := (univ : Finset (Fin m)).sigma fun i => ray A (s i) ×ˢ ray A (t i)
  let f (x : (i : Fin m) × ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ × ℝ :=
    (x.2.1.1+x.2.2.1, x.2.1.2+x.2.2.2)
  have hc : edges.card ≤ ((A+A) ×ˢ (A+A)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,p,q⟩ hx
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_sigma.mp hx).2
      exact mem_product.mpr ⟨add_mem_add (on_ray hp).1 (on_ray hq).1,
        add_mem_add (on_ray hp).2.1 (on_ray hq).2.1⟩
    · rintro ⟨i,p,q⟩ hx ⟨j,u,v⟩ hy he
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_sigma.mp hx).2
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_sigma.mp hy).2
      have ex : p.1+q.1 = u.1+v.1 := congrArg Prod.fst he
      have ey : p.2+q.2 = u.2+v.2 := congrArg Prod.snd he
      have hi := between hA (hedge i) hp hq
      have hj := between hA (hedge j) hu hv
      rw [ex,ey] at hi
      have hpos : 0 ≤ u.1+v.1 := le_of_lt (add_pos (hA _ (on_ray hu).1) (hA _ (on_ray hv).1))
      have hij : i = j := by
        rcases lt_trichotomy i j with h|h|h
        · linarith [mul_le_mul_of_nonneg_right (hsep i j h) hpos, hi.2, hj.1]
        · exact h
        · linarith [mul_le_mul_of_nonneg_right (hsep j i h) hpos, hj.2, hi.1]
      subst j
      obtain ⟨rfl,rfl⟩ := unique_sum (hedge i) hp hq hu hv ex ey
      rfl
  simpa [edges, card_sigma, pow_two] using hc

theorem rich_chain (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x)
    {k n : ℕ} (s : Fin (k+1) → ℝ) (hs : StrictMono s)
    (hn : ∀ i, n ≤ (ray A (s i)).card) : k*n^2 ≤ (A+A).card^2 := by
  classical
  have he := count_edges A hA (fun i : Fin k => s i.castSucc) (fun i : Fin k => s i.succ)
    (fun i => hs (show i.castSucc < i.succ from Nat.lt_succ_self _))
    (fun i j hij => hs.monotone (show i.succ ≤ j.castSucc from hij))
  calc
    k*n^2 = ∑ _i : Fin k, n*n := by simp [pow_two]
    _ ≤ ∑ i : Fin k, (ray A (s i.castSucc)).card * (ray A (s i.succ)).card :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hn i.castSucc) (hn i.succ)
    _ ≤ (A+A).card^2 := he



private theorem sum_by_value {α β : Type*} [DecidableEq β]
    (P : Finset α) (T : Finset β) (f : α → β) (w : α → ℕ)
    (hf : ∀ x ∈ P, f x ∈ T) :
    (∑ y ∈ T, ∑ x ∈ P.filter (fun x => f x = y), w x) = ∑ x ∈ P, w x := by
  classical
  exact Finset.sum_fiberwise_of_maps_to hf w

private theorem ray_le (A : Finset ℝ) (s : ℝ) : (ray A s).card ≤ A.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · exact fun p hp => (on_ray hp).1
  · intro p hp q hq he
    exact Prod.ext he (by rw [(on_ray hp).2.2, (on_ray hq).2.2, he])

theorem rich_count (A T : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (n : ℕ)
    (hn : ∀ s ∈ T, n ≤ (ray A s).card) :
    T.card * n^2 ≤ (A+A).card^2 + n^2 := by
  classical
  cases h : T.card with
  | zero => simp
  | succ k =>
    let e := T.orderEmbOfFin h
    have he : ∀ i, n ≤ (ray A (e i)).card :=
      by
      intro i
      apply hn
      exact T.orderEmbOfFin_mem h i
    have hb := rich_chain A hA e e.strictMono he
    simpa [Nat.succ_mul] using Nat.add_le_add_right hb (n^2)

theorem energy_bound (A T : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    ∑ s ∈ T, (ray A s).card^2 ≤
      8 * (A+A).card^2 * (Nat.log 2 A.card + 1) := by
  classical
  let r (s : ℝ) := (ray A s).card
  let J := range (Nat.log 2 A.card + 1)
  let bin (j : ℕ) := T.filter (fun s => Nat.log 2 (r s) = j)
  have hsum : ∑ j ∈ J, ∑ s ∈ bin j, r s ^ 2 = ∑ s ∈ T, r s ^ 2 := by
    apply sum_by_value
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (ray_le A s)))
  have hcard : A.card ≤ (A+A).card := by
    rcases A.eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · apply card_le_card_of_injOn (fun x => x+a)
      · exact fun x hx => add_mem_add hx ha
      · exact fun x _ y _ h => add_right_cancel h
  by_cases hA0 : A.card = 0
  · have h : A = ∅ := card_eq_zero.mp hA0
    subst A
    simp [ray]
  change ∑ s ∈ T, r s^2 ≤ _
  rw [← hsum]
  calc
    ∑ j ∈ J, ∑ s ∈ bin j, r s^2 ≤ ∑ _j ∈ J, 8*(A+A).card^2 := by
      apply sum_le_sum
      intro j hj
      let B := (bin j).filter (fun s => 0 < r s)
      have hfilter : ∑ s ∈ bin j, r s ^ 2 = ∑ s ∈ B, r s^2 := by
        symm
        apply sum_subset (filter_subset _ _)
        intro s hs hn
        have h : r s = 0 := by
          by_contra! hp
          exact hn (mem_filter.mpr ⟨hs, by omega⟩)
        simp [h]
      have hlow : ∀ s ∈ B, 2^j ≤ r s := by
        intro s hs
        obtain ⟨hs,hpos⟩ := mem_filter.mp hs
        rw [← (mem_filter.mp hs).2]
        exact Nat.pow_log_le_self _ (by omega)
      have hupp : ∀ s ∈ B, r s ≤ 2*2^j := by
        intro s hs
        obtain ⟨hs,_⟩ := mem_filter.mp hs
        rw [← (mem_filter.mp hs).2, Nat.mul_comm 2, ← pow_succ]
        exact (Nat.lt_pow_succ_log_self (by decide) _).le
      have hj' : j ≤ Nat.log 2 A.card := Nat.le_of_lt_succ (mem_range.mp hj)
      have hpow : 2^j ≤ (A+A).card :=
        (Nat.pow_le_pow_right (by decide) hj').trans ((Nat.pow_log_le_self _ hA0).trans hcard)
      have rich := rich_count A B hA (2^j) hlow
      have hp2 : (2^j)^2 ≤ (A+A).card^2 := Nat.pow_le_pow_left hpow 2
      rw [hfilter]
      calc
        ∑ s ∈ B, r s^2 ≤ ∑ _s ∈ B, (2*2^j)^2 :=
          sum_le_sum fun s hs => Nat.pow_le_pow_left (hupp s hs) 2
        _ = 4*(B.card*(2^j)^2) := by simp; ring
        _ ≤ 8*(A+A).card^2 := by omega
    _ = _ := by simp [J, Nat.mul_comm]

private theorem fiber_squares {α β : Type*} [DecidableEq β]
    (P : Finset α) (T : Finset β) (f : α → β) (hf : ∀ x ∈ P, f x ∈ T) :
    ∑ y ∈ T, (P.filter (fun x => f x = y)).card^2 =
      ((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card := by
  classical
  let Q := (P ×ˢ P).filter (fun z => f z.1 = f z.2)
  have hfib (y : β) : Q.filter (fun z => f z.1 = y) =
      P.filter (fun x => f x = y) ×ˢ P.filter (fun x => f x = y) := by
    ext ⟨a,b⟩
    simp only [Q, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩, hab⟩,hay⟩
      exact ⟨⟨ha,hay⟩,hb,hab.symm.trans hay⟩
    · rintro ⟨⟨ha, hay⟩,hb,hby⟩
      exact ⟨⟨⟨ha,hb⟩,hay.trans hby.symm⟩,hay⟩
  calc
    _ = ∑ y ∈ T, (Q.filter (fun z => f z.1 = y)).card := by
      simp only [hfib, card_product, pow_two]
    _ = Q.card := by
      simpa using (sum_by_value Q T (fun z => f z.1) (fun _ => 1)
        (fun z hz => hf _ (mem_product.mp (mem_filter.mp hz).1).1))

theorem pos_sum_product (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) :
    A.card^4 ≤ (A*A).card * (8*(A+A).card^2 * (Nat.log 2 A.card + 1)) := by
  classical
  let P := A ×ˢ A
  let f (p : ℝ × ℝ) := p.1*p.2
  let g (p : ℝ × ℝ) := p.2/p.1
  let T := P.image g
  have hf (x : ℝ × ℝ) (hx : x ∈ P) : f x ∈ A*A :=
    mul_mem_mul (mem_product.mp hx).1 (mem_product.mp hx).2
  let r (y : ℝ) := (P.filter (fun x => f x = y)).card
  have hsum : ∑ y ∈ A*A, r y = A.card^2 := by
    simpa [r,P,pow_two] using (sum_by_value P (A*A) f (fun _ => 1) hf)
  have cs : (∑ y ∈ A*A, r y)^2 ≤ (A*A).card * (∑ y ∈ A*A, (r y)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (A*A) (fun _ => (1:ℕ)) r
  rw [hsum, ← pow_mul] at cs
  have hchange : ((P ×ˢ P).filter (fun z => f z.1 = f z.2)).card ≤
      ((P ×ˢ P).filter (fun z => g z.1 = g z.2)).card := by
    let swap (p : (ℝ × ℝ) × (ℝ × ℝ)) := ((p.2.1, p.1.1), (p.1.2, p.2.2))
    apply card_le_card_of_injOn swap
    · rintro ⟨⟨a,b⟩,c,d⟩ hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨hab,hcd⟩ := mem_product.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hc,ha⟩,mem_product.mpr ⟨hb,hd⟩⟩, ?_⟩
      change a/c = d/b
      apply (div_eq_div_iff (hA c hc).ne' (hA b hb).ne').mpr
      simpa [f, mul_comm] using he
    · rintro ⟨⟨a,b⟩,c,d⟩ _ ⟨⟨u,v⟩,w,z⟩ _ he
      simpa [swap, and_assoc, and_left_comm, and_comm] using he
  have hray (s : ℝ) : P.filter (fun x => g x = s) = ray A s := by
    ext x
    simp only [P, ray, mem_filter, g]
    constructor <;> rintro ⟨hx,he⟩ <;> refine ⟨hx,?_⟩
    · exact (div_eq_iff (hA _ (mem_product.mp hx).1).ne').mp he
    · exact (div_eq_iff (hA _ (mem_product.mp hx).1).ne').mpr he
  apply cs.trans
  apply Nat.mul_le_mul_left
  calc
    _ = _ := fiber_squares P (A*A) f hf
    _ ≤ _ := hchange
    _ = ∑ s ∈ T, (P.filter (fun x => g x = s)).card^2 :=
      (fiber_squares P T g (fun x hx => mem_image_of_mem _ hx)).symm
    _ ≤ _ := by simpa only [hray] using energy_bound A T hA

private theorem signed_subset (A : Finset ℤ) (hsize : 2 ≤ A.card) :
    ∃ B : Finset ℝ, (∀ x ∈ B, 0 < x) ∧ A.card ≤ 3*B.card ∧ B.card ≤ A.card ∧
      (B+B).card ≤ (A+A).card ∧ (B*B).card ≤ (A*A).card := by
  classical
  let P := A.filter (fun x => 0 < x)
  let N := A.filter (fun x => x < 0)
  have hcov : A ⊆ insert 0 (P ∪ N) := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  have hcount : A.card ≤ P.card + N.card + 1 := by
    calc
      A.card ≤ _ := card_le_card hcov
      _ ≤ (P ∪ N).card + 1 := card_insert_le _ _
      _ ≤ _ := by have := card_union_le P N; omega
  suffices hs : ∀ (Y : Finset ℤ) (f : ℤ → ℝ), Y ⊆ A → A.card ≤ 3*Y.card →
      (∀ x ∈ Y, 0 < f x) → Function.Injective f →
      (∀ x y, f (x+y) = f x + f y) → (∀ x y, f x * f y = ((x*y : ℤ) : ℝ)) →
      ∃ B : Finset ℝ, (∀ x ∈ B, 0 < x) ∧ A.card ≤ 3*B.card ∧ B.card ≤ A.card ∧
        (B+B).card ≤ (A+A).card ∧ (B*B).card ≤ (A*A).card by
    by_cases h : N.card ≤ P.card
    · apply hs P (fun x => (x:ℝ)) (filter_subset _ _) (by omega)
      · intro x hx
        exact_mod_cast (mem_filter.mp hx).2
      · exact Int.cast_injective
      · simp
      · simp
    · apply hs N (fun x => -(x:ℝ)) (filter_subset _ _) (by omega)
      · intro x hx
        have hh : x < 0 := (mem_filter.mp hx).2
        have hh' : (x:ℝ) < 0 := by exact_mod_cast hh
        linarith
      · intro x y he
        exact_mod_cast (neg_inj.mp he)
      · simp [add_comm]
      · simp
  intro Y f hYA hYsize hpos hinj hadd hmul
  let B := Y.image f
  have hcard : B.card = Y.card := card_image_of_injective _ hinj
  refine ⟨B, ?_, by omega, by rw [hcard]; exact card_le_card hYA, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hpos _ ha
  · suffices h : B+B ⊆ (A+A).image f from (card_le_card h).trans card_image_le
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a+b,add_mem_add (hYA ha) (hYA hb),hadd a b⟩
  · suffices h : B*B ⊆ (A*A).image (fun z : ℤ => (z:ℝ)) from
      (card_le_card h).trans card_image_le
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a*b,mul_mem_mul (hYA ha) (hYA hb),(hmul a b).symm⟩

private theorem log_count {b n : ℕ} (hbn : b ≤ n) (hn : 2 ≤ n) :
    ((Nat.log 2 b : ℝ) + 1)*Real.log 2 ≤ 2*Real.log (n:ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpow : 2^(Nat.log 2 b) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right hbn)).trans (Nat.pow_log_le_self _ hn0)
  have hpr : (2:ℝ)^(Nat.log 2 b) ≤ (n:ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpr
  rw [Real.log_pow] at hlog
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_le_log (by norm_num) hnr
  linarith

end MapleSlopes

theorem MapleSlopes.integer_bound (K : ℝ) (hK : 0 < K)
    (A : Finset ℤ) (hn : 2 ≤ A.card) (hKsum : ((A+A).card : ℝ) ≤ K*A.card) :
    Real.log 2 / (1296*K^2) * (A.card : ℝ)^2 / Real.log (A.card : ℝ) ≤ (A*A).card := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B,hB,hsize,hBA,hsa,hpa⟩ := MapleSlopes.signed_subset A hn
  have hp := MapleSlopes.pos_sum_product B hB
  have h1 : A.card^4 ≤ 81 * B.card^4 := by
    calc
      A.card^4 ≤ (3*B.card)^4 := Nat.pow_le_pow_left hsize 4
      _ = _ := by ring
  have hb : A.card^4 ≤ 81*((A*A).card * (8*(A+A).card^2 * (Nat.log 2 B.card + 1))) := by
    apply h1.trans
    apply Nat.mul_le_mul_left
    apply hp.trans
    gcongr
  have hr : (A.card:ℝ)^4 ≤ 81*((A*A).card * (8*((A+A).card:ℝ)^2 * ((Nat.log 2 B.card:ℝ) + 1))) := by
    exact_mod_cast hb
  have hlog := MapleSlopes.log_count hBA hn
  have hn' : (2:ℝ) ≤ A.card := by exact_mod_cast hn
  have hnpos : 0 < (A.card:ℝ) := by linarith
  have hlpos : 0 < Real.log (A.card:ℝ) := Real.log_pos (by linarith)
  have hkpos : 0 < 1296*K^2 := by positivity
  have ht :
      (A.card:ℝ)^4 * Real.log 2 ≤
      1296 * (A*A).card * K^2 * (A.card:ℝ)^2 * Real.log (A.card:ℝ) := by
    calc
      _ ≤ (81*((A*A).card * (8*((A+A).card:ℝ)^2 * ((Nat.log 2 B.card:ℝ) + 1)))) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hr h2.le
      _ = 648*(A*A).card*((A+A).card:ℝ)^2 * (((Nat.log 2 B.card:ℝ)+1)*Real.log 2) := by ring
      _ ≤ 648*(A*A).card*(K*A.card)^2 * (2*Real.log (A.card:ℝ)) := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ hlpos, div_mul_eq_mul_div, div_le_iff₀ hkpos]
  apply (mul_le_mul_iff_left₀ (show 0 < (A.card:ℝ)^2 by positivity)).mp
  nlinarith only [ht]

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1, by norm_num, Real.log 2 / (1296*K^2), by positivity, ?_⟩
  intro A hn hs
  simpa only [Real.rpow_one] using MapleSlopes.integer_bound K hK A hn hs
