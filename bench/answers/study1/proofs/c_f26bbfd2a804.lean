import FormalConjectures.ErdosProblems.«1008»
/-! A symmetric finite-field coloring and a minimum edge cover give the bound. -/
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 1000000
namespace Polarity
variable {K V : Type*} [Field K]
def monochrome (G : SimpleGraph V) (f : V → K × K) (t : K) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (f u).1 * (f v).1 - (f u).2 - (f v).2 = t
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by linear_combination h.2⟩
  loopless := by
    constructor
    intro u h
    exact h.1.ne rfl

theorem no_rectangle {f : V → K × K} 
    {t : K} {u v a b : V} (huv : f u ≠ f v) (hab : f a ≠ f b)
    (hua : (f u).1*(f a).1 - (f u).2 - (f a).2 = t)
    (hub : (f u).1*(f b).1 - (f u).2 - (f b).2 = t)
    (hva : (f v).1*(f a).1 - (f v).2 - (f a).2 = t)
    (hvb : (f v).1*(f b).1 - (f v).2 - (f b).2 = t) : False := by
  have h : ((f u).1 - (f v).1) * ((f a).1 - (f b).1) = 0 := by
    linear_combination hua - hub - hva + hvb
  rcases mul_eq_zero.mp h with hx | hx
  · have h₁ := sub_eq_zero.mp hx
    apply huv (Prod.ext h₁ ?_)
    rw [h₁] at hua
    linear_combination hva - hua
  · have h₁ := sub_eq_zero.mp hx
    apply hab (Prod.ext h₁ ?_)
    rw [h₁] at hua
    linear_combination hub - hua
theorem free {G : SimpleGraph V} {f : V → K × K}
    (hf : Set.InjOn f G.support) (t : K) : (cycleGraph 4).Free (monochrome G f t) := by
  rintro ⟨c⟩
  have h01 := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have h03 := c.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
  have h21 := c.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide)
  have h23 := c.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  exact no_rectangle (f := f) (u := c.toHom 0) (v := c.toHom 2) (a := c.toHom 1) (b := c.toHom 3)
    (fun e => (by decide : (0 : Fin 4) ≠ 2) (c.injective' (hf ⟨_, h01.1⟩ ⟨_, h21.1⟩ e)))
    (fun e => (by decide : (1 : Fin 4) ≠ 3) (c.injective' (hf ⟨_, h01.1.symm⟩ ⟨_, h03.1.symm⟩ e)))
    h01.2 h03.2 h21.2 h23.2
end Polarity

namespace Polarity
theorem dense {V K : Type*} [Fintype V] [Field K] [Fintype K] (G : SimpleGraph V)
    (hcard : Fintype.card G.support ≤ Fintype.card (K × K)) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ G.edgeSet.ncard ≤ Fintype.card K * H.edgeSet.ncard := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : V → K × K := fun v => if h : v ∈ G.support then g ⟨v,h⟩ else 0
  have hf : Set.InjOn f G.support := by
    intro x hx y hy h
    simp only [f, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (g.injective h)
  let col : Sym2 V → K := Sym2.lift ⟨fun u v => (f u).1*(f v).1 - (f u).2 - (f v).2,
    by intro u v; ring⟩
  have hn : (univ : Finset K).card ≠ 0 := by simp
  obtain ⟨t, _, ht⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := G.edgeFinset) (t := (univ : Finset K)) (f := col)
    (b := (G.edgeFinset.card : ℝ) / (univ : Finset K).card)
    (fun _ _ => mem_univ _) univ_nonempty (by
      rw [nsmul_eq_mul]
      exact le_of_eq (by field_simp))
  let H := monochrome G f t
  have he : G.edgeFinset.filter (fun e => col e = t) = H.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet]
      rfl
  refine ⟨H, fun _ _ h => h.1, free hf t, ?_⟩
  rw [he] at ht
  have hpos : (0 : ℝ) < (univ : Finset K).card := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmul := (div_le_iff₀ hpos).mp ht
  rw [mul_comm] at hmul
  simpa only [edgeFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card, card_univ] using
    (show G.edgeFinset.card ≤ (univ : Finset K).card * H.edgeFinset.card by exact_mod_cast hmul)
end Polarity

namespace Polarity
open scoped Sym2
theorem cover {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ Fintype.card G.support ≤ 2 * H.edgeSet.ncard := by
  classical
  let P (n : ℕ) := ∃ H : SimpleGraph V, H ≤ G ∧ H.support = G.support ∧ H.edgeSet.ncard = n
  have hP : ∃ n, P n := ⟨_, G, le_rfl, rfl, rfl⟩
  obtain ⟨H, hHG, hs, hc⟩ := Nat.find_spec hP
  refine ⟨H, hHG, ?_, ?_⟩
  · rintro ⟨c⟩
    let a := c.toHom 0
    let b := c.toHom 1
    let d := c.toHom 2
    let e := c.toHom 3
    have hab : H.Adj a b := c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    have hae : H.Adj a e := c.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
    have hbd : H.Adj b d := c.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
    have heb : e ≠ b := fun h => (by decide : (3 : Fin 4) ≠ 1) (c.injective' h)
    have hda : d ≠ a := fun h => (by decide : (2 : Fin 4) ≠ 0) (c.injective' h)
    let J := H.deleteEdges {s(a,b)}
    have hsub : J ≤ H := deleteEdges_le _
    have hsup : J.support = H.support := by
      apply Set.Subset.antisymm (support_mono hsub)
      intro v hv
      obtain ⟨w, hw⟩ := (H.mem_support).mp hv
      apply (J.mem_support).mpr
      by_cases h : v = a
      · subst v
        exact ⟨e, hae, by simp [Sym2.eq_iff, hab.ne, heb]⟩
      by_cases h' : v = b
      · subst v
        exact ⟨d, hbd, by simp [Sym2.eq_iff, hda, hab.ne.symm]⟩
      exact ⟨w, hw, by simp [Sym2.eq_iff, h, h']⟩
    have hlt : J.edgeSet.ncard < H.edgeSet.ncard := by
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      refine Set.ssubset_iff_subset_ne.mpr ⟨edgeSet_subset_edgeSet.mpr hsub, ?_⟩
      intro heq
      have hmem : s(a,b) ∈ J.edgeSet := by rw [heq]; exact (H.mem_edgeSet).mpr hab
      simpa [J, edgeSet_deleteEdges] using hmem
    have hle := Nat.find_min' hP (show P J.edgeSet.ncard from ⟨J, hsub.trans hHG, hsup.trans hs, rfl⟩)
    omega
  · rw [← Nat.card_eq_fintype_card, ← hs, Nat.card_eq_fintype_card]
    calc
      Fintype.card H.support = H.support.toFinset.card := by simp
      _ = ∑ v ∈ H.support.toFinset, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ H.support.toFinset, H.degree v := by
        apply sum_le_sum
        intro v hv
        exact (H.degree_pos_iff_mem_support v).mpr (Set.mem_toFinset.mp hv)
      _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      _ = 2 * H.edgeSet.ncard := by simp only [edgeFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
end Polarity

namespace Polarity
theorem convert_bound {m h p n : ℕ} (hm : m ≤ p*h) (hp : p ≤ 2*n.sqrt)
    (hn : n ≤ 2*h) : (1/2 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) ≤ h := by
  have hp2 : p^2 ≤ 8*h := calc
    p^2 ≤ (2*n.sqrt)^2 := by gcongr
    _ = 4*(n.sqrt*n.sqrt) := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
    _ ≤ 8*h := by omega
  have hm2 : m^2 ≤ 8*h^3 := calc
    m^2 ≤ (p*h)^2 := by gcongr
    _ = p^2*h^2 := mul_pow _ _ _
    _ ≤ (8*h)*h^2 := Nat.mul_le_mul_right _ hp2
    _ = 8*h^3 := by ring
  have hmR : (m : ℝ)^2 ≤ 8*(h : ℝ)^3 := by exact_mod_cast hm2
  have hcube : ((m : ℝ) ^ (2/3 : ℝ))^3 = (m : ℝ)^2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr : (m : ℝ) ^ (2/3 : ℝ) ≤ 2*h := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [hcube]
    nlinarith
  linarith
end Polarity

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  intro V _ G
  let n := Fintype.card G.support
  by_cases hz : n = 0
  · have hnone (x : V) : x ∉ G.support := fun hx =>
      (Fintype.card_pos_iff.mpr ⟨(⟨x,hx⟩ : G.support)⟩).ne' hz
    have hG : G = ⊥ := by
      ext u v
      exact iff_of_false (fun huv => hnone u huv.mem_support_left) (by simp)
    subst G
    refine ⟨⊥, le_rfl, ?_, ?_⟩
    · rintro ⟨c⟩
      exact c.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    · simp [Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
  have hsqrt : n.sqrt ≠ 0 := (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hz)).ne'
  obtain ⟨p, hp, hpgt, hpmax⟩ := Nat.bertrand n.sqrt hsqrt
  letI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hbound : Fintype.card G.support ≤ Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card]
    exact (Nat.sqrt_lt.mp hpgt).le
  obtain ⟨F, hFG, hFfree, hnF⟩ := Polarity.cover G
  obtain ⟨J, hJG, hJfree, hmJ⟩ := Polarity.dense (K := ZMod p) G hbound
  rw [ZMod.card] at hmJ
  by_cases h : F.edgeSet.ncard ≤ J.edgeSet.ncard
  · refine ⟨J, hJG, hJfree, Polarity.convert_bound hmJ hpmax ?_⟩
    exact hnF.trans (Nat.mul_le_mul_left _ h)
  · refine ⟨F, hFG, hFfree, Polarity.convert_bound (hmJ.trans ?_) hpmax hnF⟩
    exact Nat.mul_le_mul_left _ (le_of_not_ge h)
