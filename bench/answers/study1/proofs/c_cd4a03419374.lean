import FormalConjectures.ErdosProblems.«1008»
/-! Color classes for the four-cycle problem. -/
open SimpleGraph Finset
namespace Submission
variable {V K : Type} [Field K]
def shade (p : V → K × K) (x y : V) : K :=
  (p x).2 + (p y).2 - (p x).1 * (p y).1

theorem shade_comm (p : V → K × K) (x y : V) : shade p x y = shade p y x := by
  unfold shade
  ring

theorem shade_rectangle (p : V → K × K) (hp : Function.Injective p)
    {a b c d : V} {t : K}
    (h₁ : shade p a b = t) (h₂ : shade p c b = t)
    (h₃ : shade p a d = t) (h₄ : shade p c d = t) : a = c ∨ b = d := by
  unfold shade at *
  have hz : ((p a).1 - (p c).1) * ((p b).1 - (p d).1) = 0 := by
    linear_combination -h₁ + h₂ + h₃ - h₄
  rcases mul_eq_zero.mp hz with h | h
  · left
    have he := sub_eq_zero.mp h
    apply hp
    apply Prod.ext he
    rw [he] at h₁
    linear_combination h₁ - h₂
  · right
    have he := sub_eq_zero.mp h
    apply hp
    apply Prod.ext he
    rw [he] at h₁
    linear_combination h₁ - h₃
theorem free_of_rect (H : SimpleGraph V)
    (h : ∀ {a b c d}, H.Adj a b → H.Adj c b → H.Adj a d → H.Adj c d →
      a = c ∨ b = d) : (cycleGraph 4).Free H := by
  rintro ⟨f⟩
  have h₁ := f.toHom.map_rel' (show (cycleGraph 4).Adj 0 1 by decide)
  have h₂ := f.toHom.map_rel' (show (cycleGraph 4).Adj 2 1 by decide)
  have h₃ := f.toHom.map_rel' (show (cycleGraph 4).Adj 0 3 by decide)
  have h₄ := f.toHom.map_rel' (show (cycleGraph 4).Adj 2 3 by decide)
  rcases h h₁ h₂ h₃ h₄ with e | e
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective' e)
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective' e)
theorem finite_set_count {X : Type} (s : Set X) [Fintype s] : s.ncard = Fintype.card s := by
  exact (Set.fintypeCard_eq_ncard s).symm
def layer (G : SimpleGraph V) (p : V → K × K) (t : K) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ shade p x y = t
  symm := ⟨fun x y h => ⟨h.1.symm, (shade_comm p y x).trans h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem layer_free (G : SimpleGraph V) (p : V → K × K)
    (hp : Set.InjOn p G.support) (t : K) : (cycleGraph 4).Free (layer G p t) := by
  apply free_of_rect
  intro a b c d hab hcb had hcd
  rcases shade_rectangle (id : K × K → K × K) Function.injective_id
      (a := p a) (b := p b) (c := p c) (d := p d) hab.2 hcb.2 had.2 hcd.2 with e | e
  · exact Or.inl (hp (G.mem_support.mpr ⟨_,hab.1⟩) (G.mem_support.mpr ⟨_,hcb.1⟩) e)
  · exact Or.inr (hp (G.mem_support.mpr ⟨_,hab.1.symm⟩) (G.mem_support.mpr ⟨_,had.1.symm⟩) e)

theorem edgeCount_eq [Fintype V] (G : SimpleGraph V) [Fintype ↑G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [SimpleGraph.edgeFinset_card, finite_set_count]

theorem grid_bound [Fintype V] [Fintype K] (G : SimpleGraph V)
    (p : V → K × K) (hp : Set.InjOn p G.support) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ G.edgeSet.ncard ≤ Fintype.card K * H.edgeSet.ncard := by
  classical
  let color : Sym2 V → K := Sym2.lift ⟨shade p, shade_comm p⟩
  let k := Fintype.card K
  have hk : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := G.edgeFinset) (t := (Finset.univ : Finset K)) (f := color)
    (b := (G.edgeFinset.card : ℝ) / k) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [nsmul_eq_mul, Finset.card_univ]; change (k : ℝ) * (_ / k) ≤ _; exact le_of_eq (by field_simp))
  let H := layer G p t
  have he : G.edgeFinset.filter (fun e => color e = t) = H.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rfl
  rw [he] at ht
  have h := (div_le_iff₀ hk).mp ht
  rw [edgeCount_eq, edgeCount_eq] at h
  refine ⟨H, fun _ _ e => e.1, layer_free G p hp t, ?_⟩
  rw [mul_comm]
  exact_mod_cast h
theorem support_big_piece [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ G.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  obtain ⟨F, hFG, hacyc, hr⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
  refine ⟨F, hFG, (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp hacyc) 4 (by decide), ?_⟩
  have hdeg (v : V) (hv : v ∈ G.support.toFinset) : 1 ≤ F.degree v := by
    obtain ⟨w,hw⟩ := G.mem_support.mp (Set.mem_toFinset.mp hv)
    apply (F.degree_pos_iff_mem_support v).mpr
    apply SimpleGraph.mem_support_of_reachable hw.ne
    rw [hr]
    exact hw.reachable
  calc
    G.support.ncard = ∑ _v ∈ G.support.toFinset, (1:ℕ) := by
      rw [Set.ncard_eq_toFinset_card' G.support]
      simp
    _ ≤ ∑ v ∈ G.support.toFinset, F.degree v := Finset.sum_le_sum hdeg
    _ ≤ ∑ v, F.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * F.edgeSet.ncard := by rw [F.sum_degrees_eq_twice_card_edges, edgeCount_eq]
theorem real_bound {m n p a b : ℕ} (hf : n ≤ 2 * a) (hl : m ≤ p * b)
    (hp : p*p ≤ 4*n) :
    (1/2:ℝ) * (m:ℝ) ^ (2/3:ℝ) ≤ (max a b : ℕ) := by
  let k := max a b
  have h₁ : n ≤ 2*k := hf.trans (Nat.mul_le_mul_left _ (le_max_left ..))
  have h₂ : m ≤ p*k := hl.trans (Nat.mul_le_mul_left _ (le_max_right ..))
  have h₃ : p*p ≤ 8*k := by omega
  have h₄ : m^2 ≤ (2*k)^3 := calc
    m^2 ≤ (p*k)^2 := Nat.pow_le_pow_left h₂ _
    _ = (p*p)*(k*k) := by ring
    _ ≤ (8*k)*(k*k) := Nat.mul_le_mul_right _ h₃
    _ = (2*k)^3 := by ring
  have h₅ : (m:ℝ)^2 ≤ (2*(k:ℝ))^3 := by exact_mod_cast h₄
  have h₆ := Real.rpow_le_rpow (sq_nonneg (m:ℝ)) h₅ (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast_mul (by positivity) 2, ← Real.rpow_natCast_mul (by positivity) 3] at h₆
  norm_num at h₆
  change _ ≤ (k:ℝ)
  linarith
theorem result : type_of% @Erdos1008.erdos_1008 := by
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  intro V _ G
  by_cases hn : G.support.ncard = 0
  · have hs : G.support = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hn
    have hG : G = ⊥ := by
      apply le_antisymm _ bot_le
      intro x y h
      have hx := G.mem_support.mpr ⟨y,h⟩
      simp [hs] at hx
    subst G
    refine ⟨⊥, le_rfl, free_of_rect _ (by intro a b c d h; exact False.elim h), ?_⟩
    simp
  let n := G.support.ncard
  obtain ⟨p, hprime, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n.sqrt
    (Nat.ne_of_gt (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)))
  let _ : Fact p.Prime := ⟨hprime⟩
  have hcap : n ≤ p*p := (Nat.sqrt_lt.mp hgt).le
  have hsmall : p*p ≤ 4*n := calc
    p*p ≤ (2*n.sqrt)*(2*n.sqrt) := Nat.mul_le_mul hle hle
    _ = 4*(n.sqrt*n.sqrt) := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ (Nat.sqrt_le n)
  have hcard : Fintype.card G.support ≤ Fintype.card (ZMod p × ZMod p) := by
    simpa only [Fintype.card_prod, ZMod.card, n, finite_set_count] using hcap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let label (v : V) := if h : v ∈ G.support then e ⟨v,h⟩ else (0,0)
  have hinj : Set.InjOn label G.support := by
    intro a ha b hb hab
    simp only [label, dif_pos ha, dif_pos hb] at hab
    exact congrArg Subtype.val (e.injective hab)
  obtain ⟨A, ha, hfa, ea⟩ := support_big_piece G
  obtain ⟨B, hb, hfb, eb⟩ := grid_bound G label hinj
  rw [ZMod.card] at eb
  have bound := real_bound ea eb hsmall
  by_cases h : A.edgeSet.ncard ≤ B.edgeSet.ncard
  · exact ⟨B, hb, hfb, by simpa [max_eq_right h] using bound⟩
  · exact ⟨A, ha, hfa, by simpa [max_eq_left (le_of_not_ge h)] using bound⟩

end Submission
