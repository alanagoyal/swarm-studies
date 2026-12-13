import FormalConjectures.ErdosProblems.«818»

/-!
# Proof of Erdős Problem 818 (via Solymosi's sum-product bound)

We prove Solymosi's inequality (2009): for every finite set `A ⊆ ℤ` with `|A| ≥ 2`,
`|A| ^ 4 ≤ 2048 * (Nat.log 2 |A| + 1) * |A + A| ^ 2 * |A * A|`,
from which both `Erdos818.erdos_818.variants.solymosi` and `Erdos818.erdos_818`
(with `C = 1` and `c = Real.log 2 / (4096 * K ^ 2)`) follow immediately.
-/

open scoped Pointwise
open Finset

namespace Erdos818Proof

private def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

private def ray (B : Finset ℤ) (s : ℚ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun p => slope p = s)

private def slopes (B : Finset ℤ) : Finset ℚ :=
  (B ×ˢ B).image slope

private def prodFiber (B : Finset ℤ) (x : ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun p => p.1 * p.2 = x)

private lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) - 2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
          ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      calc ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ j ∈ s, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) := by
              congr 1; ext j; ring
        _ = (∑ _j ∈ s, (f i : ℤ) ^ 2) - (∑ j ∈ s, 2 * (f i : ℤ) * (f j : ℤ)) +
              (∑ j ∈ s, (f j : ℤ) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
              (∑ j ∈ s, (f j : ℤ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) =
        2 * (∑ i ∈ s, (f i : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  have hle : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) := by
    linarith
  exact_mod_cast hle

private lemma ray_card_le {B : Finset ℤ} (hB : ∀ b ∈ B, 0 < b) (s : ℚ) :
    (ray B s).card ≤ B.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq hpq
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hp1 : 0 < p.1 := hB p.1 (Finset.mem_product.mp hp'.1).1
    have hne : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hp1.ne'
    have hslope : (p.2 : ℚ) / (p.1 : ℚ) = (q.2 : ℚ) / (p.1 : ℚ) := by
      have : slope p = slope q := hp'.2.trans hq'.2.symm
      simpa [slope, hpq] using this
    have hyq : (p.2 : ℚ) = (q.2 : ℚ) := (div_left_inj' hne).mp hslope
    have hy : p.2 = q.2 := Int.cast_injective hyq
    exact Prod.ext hpq hy

private lemma ray_card_pos {B : Finset ℤ} {s : ℚ} (hs : s ∈ slopes B) :
    0 < (ray B s).card := by
  rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

private lemma card_pow_four_le_mul_energy {B : Finset ℤ} (hB : ∀ b ∈ B, 0 < b) :
    B.card ^ 4 ≤ (B * B).card * ∑ s ∈ slopes B, (ray B s).card ^ 2 := by
  have hsum : ∑ x ∈ B * B, (prodFiber B x).card = B.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 * p.2)
      (s := B ×ˢ B) (t := B * B) (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.mul_mem_mul h1 h2)
    rw [Finset.card_product, ← sq] at h
    simpa [prodFiber] using h.symm
  have hcs : B.card ^ 4 ≤ (B * B).card * ∑ x ∈ B * B, (prodFiber B x).card ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_nat (B * B) (fun x => (prodFiber B x).card)
    rw [hsum] at h
    calc B.card ^ 4 = (B.card ^ 2) ^ 2 := by ring
      _ ≤ (B * B).card * ∑ x ∈ B * B, (prodFiber B x).card ^ 2 := h
  -- Relate multiplicative energy by products to multiplicative energy by slopes
  let E_mul := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 * q.1.2 = q.2.1 * q.2.2)
  let E_div := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => slope q.1 = slope q.2)
  have hEmul : E_mul.card = ∑ x ∈ B * B, (prodFiber B x).card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 * q.1.2)
      (s := E_mul) (t := B * B) (fun q hq => by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        rcases Finset.mem_product.mp h1 with ⟨ha, hb⟩
        exact Finset.mul_mem_mul ha hb)
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hset : E_mul.filter (fun q => q.1.1 * q.1.2 = x) = prodFiber B x ×ˢ prodFiber B x := by
      ext ⟨p, r⟩
      simp only [E_mul, prodFiber, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hr⟩, hpr⟩, hpx⟩
        exact ⟨⟨hp, hpx⟩, ⟨hr, hpr.symm.trans hpx⟩⟩
      · rintro ⟨⟨hp, hpx⟩, ⟨hr, hrx⟩⟩
        exact ⟨⟨⟨hp, hr⟩, hpx.trans hrx.symm⟩, hpx⟩
    rw [hset, Finset.card_product, sq]
  have hEdiv : E_div.card = ∑ s ∈ slopes B, (ray B s).card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => slope q.1)
      (s := E_div) (t := slopes B) (fun q hq => by
        have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_image_of_mem slope h1)
    rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hset : E_div.filter (fun q => slope q.1 = s) = ray B s ×ˢ ray B s := by
      ext ⟨p, r⟩
      simp only [E_div, ray, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hr⟩, hpr⟩, hps⟩
        exact ⟨⟨hp, hps⟩, ⟨hr, hpr.symm.trans hps⟩⟩
      · rintro ⟨⟨hp, hps⟩, ⟨hr, hrs⟩⟩
        exact ⟨⟨⟨hp, hr⟩, hps.trans hrs.symm⟩, hps⟩
    rw [hset, Finset.card_product, sq]
  have hEeq : E_mul.card = E_div.card := by
    refine Finset.card_bij (fun q _ => ((q.2.1, q.1.2), (q.1.1, q.2.2))) ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
      simp only [E_mul, E_div, Finset.mem_filter, Finset.mem_product] at hq ⊢
      rcases hq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, habcd⟩
      refine ⟨⟨⟨hc, hb⟩, ⟨ha, hd⟩⟩, ?_⟩
      have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hB a ha).ne'
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (hB c hc).ne'
      simp only [slope]
      rw [div_eq_div_iff hc0 ha0]
      have : (a : ℚ) * (b : ℚ) = (c : ℚ) * (d : ℚ) := by exact_mod_cast habcd
      linarith
    · intro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro ⟨⟨c, b⟩, ⟨a, d⟩⟩ hr
      refine ⟨((a, b), (c, d)), ?_, rfl⟩
      simp only [E_mul, E_div, Finset.mem_filter, Finset.mem_product] at hr ⊢
      rcases hr with ⟨⟨⟨hc, hb⟩, ⟨ha, hd⟩⟩, hsl⟩
      refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
      have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hB a ha).ne'
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (hB c hc).ne'
      simp only [slope] at hsl
      rw [div_eq_div_iff hc0 ha0] at hsl
      have hq : (a : ℚ) * (b : ℚ) = (c : ℚ) * (d : ℚ) := by linarith
      exact_mod_cast hq
  rw [← hEdiv, ← hEeq, hEmul]
  exact hcs

private lemma dyadic_sum_le {B : Finset ℤ} (hB : ∀ b ∈ B, 0 < b) (hBne : B.Nonempty)
    (j : ℕ) (D : Finset ℚ)
    (hD : ∀ s ∈ D, 2 ^ j ≤ (ray B s).card ∧ (ray B s).card ≤ 2 ^ (j + 1)) :
    ∑ s ∈ D, (ray B s).card ^ 2 ≤ 8 * (B + B).card ^ 2 := by
  by_cases hD0 : D.card = 0
  · simp [Finset.card_eq_zero.mp hD0]
  by_cases hD1 : D.card = 1
  · rcases Finset.card_eq_one.mp hD1 with ⟨s, rfl⟩
    rw [Finset.sum_singleton]
    have h1 : (ray B s).card ≤ B.card := ray_card_le hB s
    rcases hBne with ⟨b₀, hb₀⟩
    have h2 : B.card ≤ (B + B).card := by
      refine Finset.card_le_card_of_injOn (fun b => b + b₀) ?_ ?_
      · intro b hb; exact Finset.add_mem_add hb hb₀
      · intro b₁ _ b₂ _ h; exact add_right_cancel h
    have h3 : (ray B s).card ^ 2 ≤ (B + B).card ^ 2 :=
      Nat.pow_le_pow_left (h1.trans h2) 2
    omega
  have hm : 2 ≤ D.card := by omega
  set m := D.card
  let f : Fin m ↪o ℚ := D.orderEmbOfFin rfl
  let idx0 : Fin (m - 1) → Fin m := fun i => ⟨i.1, by omega⟩
  let idx1 : Fin (m - 1) → Fin m := fun i => ⟨i.1 + 1, by omega⟩
  let addPair : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
  let P : Fin (m - 1) → Finset (ℤ × ℤ) :=
    fun i => (ray B (f (idx0 i)) ×ˢ ray B (f (idx1 i))).image addPair
  have hP_sub : ∀ i : Fin (m - 1), P i ⊆ (B + B) ×ˢ (B + B) := by
    intro i z hz
    rcases Finset.mem_image.mp hz with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp1, hp2⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hq1, hq2⟩
    exact Finset.mem_product.mpr ⟨Finset.add_mem_add hp1 hq1, Finset.add_mem_add hp2 hq2⟩
  have hP_slope : ∀ (i : Fin (m - 1)) (z : ℤ × ℤ), z ∈ P i →
      f (idx0 i) < slope z ∧ slope z < f (idx1 i) := by
    intro i z hz
    rcases Finset.mem_image.mp hz with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    have hp1 : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast hB p.1 (Finset.mem_product.mp hp'.1).1
    have hq1 : (0 : ℚ) < (q.1 : ℚ) := by exact_mod_cast hB q.1 (Finset.mem_product.mp hq'.1).1
    have hst : f (idx0 i) < f (idx1 i) :=
      f.strictMono (by show (idx0 i).1 < (idx1 i).1; dsimp [idx0, idx1]; omega)
    have hp2 : (p.2 : ℚ) = f (idx0 i) * (p.1 : ℚ) := (div_eq_iff hp1.ne').mp hp'.2
    have hq2 : (q.2 : ℚ) = f (idx1 i) * (q.1 : ℚ) := (div_eq_iff hq1.ne').mp hq'.2
    have hden : (0 : ℚ) < (p.1 : ℚ) + (q.1 : ℚ) := by linarith
    have hsl : slope (addPair (p, q)) = ((p.2 : ℚ) + (q.2 : ℚ)) / ((p.1 : ℚ) + (q.1 : ℚ)) := by
      simp [slope, addPair]
    rw [hsl, hp2, hq2]
    constructor
    · rw [lt_div_iff₀ hden]; nlinarith
    · rw [div_lt_iff₀ hden]; nlinarith
  have hP_disj : ((Finset.univ : Finset (Fin (m - 1))) : Set (Fin (m - 1))).PairwiseDisjoint P := by
    intro i _ k _ hik
    refine Finset.disjoint_left.mpr fun z hzi hzk => ?_
    have hi := hP_slope i z hzi
    have hk := hP_slope k z hzk
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · have hle : f (idx1 i) ≤ f (idx0 k) :=
        f.monotone (show (idx1 i).1 ≤ (idx0 k).1 by dsimp [idx0, idx1]; have := Fin.lt_def.mp hlt; omega)
      linarith
    · have hle : f (idx1 k) ≤ f (idx0 i) :=
        f.monotone (show (idx1 k).1 ≤ (idx0 i).1 by dsimp [idx0, idx1]; have := Fin.lt_def.mp hgt; omega)
      linarith
  have hP_card : ∀ i : Fin (m - 1), (2 ^ j) ^ 2 ≤ (P i).card := by
    intro i
    have hinj : Set.InjOn addPair ↑(ray B (f (idx0 i)) ×ˢ ray B (f (idx1 i))) := by
      intro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hpq) with ⟨hp, hq⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hpq') with ⟨hp', hq'⟩
      have hpf := Finset.mem_filter.mp hp
      have hqf := Finset.mem_filter.mp hq
      have hpf' := Finset.mem_filter.mp hp'
      have hqf' := Finset.mem_filter.mp hq'
      have hp1 : (p.1 : ℚ) ≠ 0 := by exact_mod_cast (hB p.1 (Finset.mem_product.mp hpf.1).1).ne'
      have hq1 : (q.1 : ℚ) ≠ 0 := by exact_mod_cast (hB q.1 (Finset.mem_product.mp hqf.1).1).ne'
      have hp1' : (p'.1 : ℚ) ≠ 0 := by exact_mod_cast (hB p'.1 (Finset.mem_product.mp hpf'.1).1).ne'
      have hq1' : (q'.1 : ℚ) ≠ 0 := by exact_mod_cast (hB q'.1 (Finset.mem_product.mp hqf'.1).1).ne'
      have hp2 : (p.2 : ℚ) = f (idx0 i) * (p.1 : ℚ) := (div_eq_iff hp1).mp hpf.2
      have hq2 : (q.2 : ℚ) = f (idx1 i) * (q.1 : ℚ) := (div_eq_iff hq1).mp hqf.2
      have hp2' : (p'.2 : ℚ) = f (idx0 i) * (p'.1 : ℚ) := (div_eq_iff hp1').mp hpf'.2
      have hq2' : (q'.2 : ℚ) = f (idx1 i) * (q'.1 : ℚ) := (div_eq_iff hq1').mp hqf'.2
      have hst : f (idx0 i) < f (idx1 i) :=
        f.strictMono (by show (idx0 i).1 < (idx1 i).1; dsimp [idx0, idx1]; omega)
      have hx : (p.1 : ℚ) + (q.1 : ℚ) = (p'.1 : ℚ) + (q'.1 : ℚ) := by
        exact_mod_cast (Prod.mk.inj heq).1
      have hy : (p.2 : ℚ) + (q.2 : ℚ) = (p'.2 : ℚ) + (q'.2 : ℚ) := by
        exact_mod_cast (Prod.mk.inj heq).2
      have hmul : (f (idx0 i) - f (idx1 i)) * ((p.1 : ℚ) - (p'.1 : ℚ)) = 0 := by
        linear_combination hy - hp2 - hq2 + hp2' + hq2' - f (idx1 i) * hx
      have hne : f (idx0 i) - f (idx1 i) ≠ 0 := sub_ne_zero.mpr hst.ne
      have hp1eq : (p.1 : ℚ) = (p'.1 : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
      have hq1eq : (q.1 : ℚ) = (q'.1 : ℚ) := by linarith
      have hp2eq : (p.2 : ℚ) = (p'.2 : ℚ) := by rw [hp2, hp2', hp1eq]
      have hq2eq : (q.2 : ℚ) = (q'.2 : ℚ) := by rw [hq2, hq2', hq1eq]
      exact Prod.ext
        (Prod.ext (Int.cast_injective hp1eq) (Int.cast_injective hp2eq))
        (Prod.ext (Int.cast_injective hq1eq) (Int.cast_injective hq2eq))
    have hcard : (P i).card = (ray B (f (idx0 i))).card * (ray B (f (idx1 i))).card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product]
    rw [hcard, sq]
    have h0 := (hD (f (idx0 i)) (Finset.orderEmbOfFin_mem D rfl (idx0 i))).1
    have h1 := (hD (f (idx1 i)) (Finset.orderEmbOfFin_mem D rfl (idx1 i))).1
    exact Nat.mul_le_mul h0 h1
  have hmain : (m - 1) * (2 ^ j) ^ 2 ≤ (B + B).card ^ 2 := by
    calc (m - 1) * (2 ^ j) ^ 2
        = ∑ _i : Fin (m - 1), (2 ^ j) ^ 2 := by simp
      _ ≤ ∑ i : Fin (m - 1), (P i).card := Finset.sum_le_sum fun i _ => hP_card i
      _ = (Finset.univ.biUnion P).card := (Finset.card_biUnion hP_disj).symm
      _ ≤ ((B + B) ×ˢ (B + B)).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => hP_sub i)
      _ = (B + B).card ^ 2 := by rw [Finset.card_product, sq]
  have hsum_le : ∑ s ∈ D, (ray B s).card ^ 2 ≤ m * (2 ^ (j + 1)) ^ 2 := by
    calc ∑ s ∈ D, (ray B s).card ^ 2
        ≤ ∑ _s ∈ D, (2 ^ (j + 1)) ^ 2 :=
            Finset.sum_le_sum fun s hs => Nat.pow_le_pow_left (hD s hs).2 2
      _ = m * (2 ^ (j + 1)) ^ 2 := by simp [m]
  have hpow : (2 ^ (j + 1)) ^ 2 = 4 * (2 ^ j) ^ 2 := by ring
  have hm2 : m ≤ 2 * (m - 1) := by omega
  calc ∑ s ∈ D, (ray B s).card ^ 2
      ≤ m * (2 ^ (j + 1)) ^ 2 := hsum_le
    _ = 4 * (m * (2 ^ j) ^ 2) := by rw [hpow]; ring
    _ ≤ 4 * (2 * (m - 1) * (2 ^ j) ^ 2) := by gcongr
    _ = 8 * ((m - 1) * (2 ^ j) ^ 2) := by ring
    _ ≤ 8 * (B + B).card ^ 2 := by gcongr

private lemma solymosi_pos {B : Finset ℤ} (hB : ∀ b ∈ B, 0 < b) (hBne : B.Nonempty) :
    B.card ^ 4 ≤ 8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 * (B * B).card := by
  have hpart : ∑ s ∈ slopes B, (ray B s).card ^ 2 =
      ∑ j ∈ Finset.range (Nat.log 2 B.card + 1),
        ∑ s ∈ (slopes B).filter (fun s => Nat.log 2 (ray B s).card = j), (ray B s).card ^ 2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (g := fun s => Nat.log 2 (ray B s).card) (fun s _ => by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (ray_card_le hB s))) _
  have hE : ∑ s ∈ slopes B, (ray B s).card ^ 2 ≤
      8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 := by
    rw [hpart]
    calc ∑ j ∈ Finset.range (Nat.log 2 B.card + 1),
            ∑ s ∈ (slopes B).filter (fun s => Nat.log 2 (ray B s).card = j), (ray B s).card ^ 2
        ≤ ∑ _j ∈ Finset.range (Nat.log 2 B.card + 1), (8 * (B + B).card ^ 2) := by
            refine Finset.sum_le_sum fun j _ => dyadic_sum_le hB hBne j _ fun s hs => ?_
            rcases Finset.mem_filter.mp hs with ⟨hsS, hj⟩
            have hpos : (ray B s).card ≠ 0 := (ray_card_pos hsS).ne'
            rw [← hj]
            exact ⟨Nat.pow_log_le_self 2 hpos,
              (Nat.lt_pow_succ_log_self (by norm_num) (ray B s).card).le⟩
      _ = (Nat.log 2 B.card + 1) * (8 * (B + B).card ^ 2) := by simp
      _ = 8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 := by ring
  calc B.card ^ 4
      ≤ (B * B).card * ∑ s ∈ slopes B, (ray B s).card ^ 2 := card_pow_four_le_mul_energy hB
    _ ≤ (B * B).card * (8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2) :=
        Nat.mul_le_mul_left _ hE
    _ = 8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 * (B * B).card := by ring

private lemma solymosi_int {A : Finset ℤ} (hA : 2 ≤ A.card) :
    A.card ^ 4 ≤ 2048 * (Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
  let Apos := A.filter (fun a : ℤ => 0 < a)
  let Aneg0 := A.filter (fun a : ℤ => a < 0)
  let Aneg := Aneg0.image (fun a : ℤ => -a)
  have hAneg_card : Aneg.card = Aneg0.card :=
    Finset.card_image_of_injective Aneg0 neg_injective
  have hcov : A ⊆ Apos ∪ Aneg0 ∪ {0} := by
    intro a ha
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hlt⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hgt⟩))
  have hcard_cov : A.card ≤ Apos.card + Aneg.card + 1 := by
    calc A.card
        ≤ (Apos ∪ Aneg0 ∪ {0}).card := Finset.card_le_card hcov
      _ ≤ (Apos ∪ Aneg0).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ Apos.card + Aneg0.card + 1 := by
          have := Finset.card_union_le Apos Aneg0
          simp only [Finset.card_singleton]
          omega
      _ = Apos.card + Aneg.card + 1 := by rw [hAneg_card]
  let B : Finset ℤ := if Aneg.card ≤ Apos.card then Apos else Aneg
  have hBpos : ∀ b ∈ B, 0 < b := by
    intro b hb
    dsimp [B] at hb
    split_ifs at hb with hcmp
    · exact (Finset.mem_filter.mp hb).2
    · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      have := (Finset.mem_filter.mp ha).2
      omega
  have hA_le_4B : A.card ≤ 4 * B.card := by
    dsimp [B]
    split_ifs with hcmp <;> omega
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hB_le_A : B.card ≤ A.card := by
    dsimp [B]
    split_ifs with hcmp
    · exact Finset.card_filter_le A _
    · rw [hAneg_card]; exact Finset.card_filter_le A _
  have hBadd : (B + B).card ≤ (A + A).card := by
    dsimp [B]
    split_ifs with hcmp
    · exact Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ A) (Finset.filter_subset _ A))
    · have hsub : (Aneg + Aneg).image (fun x : ℤ => -x) ⊆ A + A := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        have hab : -(-a + -b) = a + b := by ring
        rw [hab]
        exact Finset.add_mem_add (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      rw [← Finset.card_image_of_injective (Aneg + Aneg) neg_injective]
      exact Finset.card_le_card hsub
  have hBmul : (B * B).card ≤ (A * A).card := by
    dsimp [B]
    split_ifs with hcmp
    · exact Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ A) (Finset.filter_subset _ A))
    · have hsub : Aneg * Aneg ⊆ A * A := by
        intro y hy
        rcases Finset.mem_mul.mp hy with ⟨u, hu, v, hv, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
        rw [neg_mul_neg]
        exact Finset.mul_mem_mul (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      exact Finset.card_le_card hsub
  have hlog : Nat.log 2 B.card + 1 ≤ Nat.log 2 A.card + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hB_le_A) 1
  have hsol := solymosi_pos hBpos hBne
  calc A.card ^ 4
      ≤ (4 * B.card) ^ 4 := Nat.pow_le_pow_left hA_le_4B 4
    _ = 256 * B.card ^ 4 := by ring
    _ ≤ 256 * (8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 * (B * B).card) :=
        Nat.mul_le_mul_left 256 hsol
    _ = 2048 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 * (B * B).card := by ring
    _ ≤ 2048 * (Nat.log 2 A.card + 1) * (A + A).card ^ 2 * (A * A).card := by
        gcongr

private lemma nat_log_two_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n : ℝ) + 1) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem solymosi_variant : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨Real.log 2 / (4096 * K ^ 2), ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · intro A hA hAA
    have hsol_nat := solymosi_int hA
    have hsol : (A.card : ℝ) ^ 4 ≤
        2048 * ((Nat.log 2 A.card : ℝ) + 1) * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
      exact_mod_cast hsol_nat
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn2 : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    have hn_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
    have hlogn_pos : 0 < Real.log (A.card : ℝ) := Real.log_pos (by linarith)
    have hlog_bd := nat_log_two_add_one_le hA
    have hAA_sq : ((A + A).card : ℝ) ^ 2 ≤ (K * (A.card : ℝ)) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((A + A).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul : Real.log 2 * (A.card : ℝ) ^ 4 ≤
        (4096 * K ^ 2 * Real.log (A.card : ℝ) * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
      have h1 : Real.log 2 * (A.card : ℝ) ^ 4 ≤
          2048 * (((Nat.log 2 A.card : ℝ) + 1) * Real.log 2) *
            ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsol hlog2.le
        linarith
      have h2 : 2048 * (((Nat.log 2 A.card : ℝ) + 1) * Real.log 2) *
            ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) ≤
          2048 * (2 * Real.log (A.card : ℝ)) * (K * (A.card : ℝ)) ^ 2 * ((A * A).card : ℝ) := by
        have hnonneg1 : 0 ≤ ((A + A).card : ℝ) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ ((A * A).card : ℝ) := Nat.cast_nonneg _
        have hnonneg3 : 0 ≤ ((Nat.log 2 A.card : ℝ) + 1) * Real.log 2 := by positivity
        calc 2048 * (((Nat.log 2 A.card : ℝ) + 1) * Real.log 2) *
                ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ)
            ≤ 2048 * (2 * Real.log (A.card : ℝ)) *
                ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by gcongr
          _ ≤ 2048 * (2 * Real.log (A.card : ℝ)) *
                (K * (A.card : ℝ)) ^ 2 * ((A * A).card : ℝ) := by gcongr
      linarith
    have hdiv : Real.log 2 * (A.card : ℝ) ^ 2 ≤
        4096 * K ^ 2 * Real.log (A.card : ℝ) * ((A * A).card : ℝ) := by
      have hsq : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      nlinarith
    rw [div_le_iff₀ hlogn_pos]
    have h4096 : (0 : ℝ) < 4096 * K ^ 2 := by positivity
    calc Real.log 2 / (4096 * K ^ 2) * (A.card : ℝ) ^ 2
        = (Real.log 2 * (A.card : ℝ) ^ 2) / (4096 * K ^ 2) := by ring
      _ ≤ (4096 * K ^ 2 * Real.log (A.card : ℝ) * ((A * A).card : ℝ)) / (4096 * K ^ 2) := by
          gcongr
      _ = ((A * A).card : ℝ) * Real.log (A.card : ℝ) := by
          field_simp

end Erdos818Proof

theorem Submission.result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  rcases Erdos818Proof.solymosi_variant K hK with ⟨c, hc, hbound⟩
  refine ⟨1, by norm_num, c, hc, fun A hA hAA => ?_⟩
  rw [Real.rpow_one]
  exact hbound A hA hAA