import FormalConjectures.ErdosProblems.«1008»
/-! A two-case construction for the four-cycle problem. -/
open SimpleGraph Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace E1008
variable {V : Type} [Fintype V]

lemma noSquare (H : SimpleGraph V)
    (h : ∀ a b c d : V, H.Adj a b → H.Adj c b → H.Adj c d → H.Adj a d →
      a ≠ c → b ≠ d → False) : (cycleGraph 4).Free H := by
  rintro ⟨f⟩
  apply h (f.toHom 0) (f.toHom 1) (f.toHom 2) (f.toHom 3)
  · exact f.toHom.map_adj (by decide)
  · exact f.toHom.map_adj (by decide)
  · exact f.toHom.map_adj (by decide)
  · exact f.toHom.map_adj (by decide)
  · exact fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective' e)
  · exact fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective' e)

def restrictEdges (G : SimpleGraph V) (P : Sym2 V → Prop) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ P s(x,y)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := by
    constructor
    exact fun x h => h.1.ne rfl

lemma alg {K : Type} [Field K] (u v w z : K × K) (t : K)
    (h₁ : u.2 + v.2 - u.1 * v.1 = t) (h₂ : w.2 + v.2 - w.1 * v.1 = t)
    (h₃ : w.2 + z.2 - w.1 * z.1 = t) (h₄ : u.2 + z.2 - u.1 * z.1 = t) :
    u = w ∨ v = z := by
  have h : (u.1 - w.1) * (v.1 - z.1) = 0 := by linear_combination -h₁ + h₂ - h₃ + h₄
  rcases mul_eq_zero.mp h with e | e
  · left
    have e' := sub_eq_zero.mp e
    rw [e'] at h₁
    exact Prod.ext e' (by linear_combination h₁ - h₂)
  · right
    have e' := sub_eq_zero.mp e
    rw [e'] at h₂
    exact Prod.ext e' (by linear_combination h₂ - h₃)

lemma descending (G : SimpleGraph V) (S : Set V) (f : V → V) (r : V → ℤ)
    (hf : ∀ x ∈ S, G.Adj x (f x)) (hr : ∀ x ∈ S, r (f x) < r x) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ S.ncard ≤ H.edgeSet.ncard := by
  let H : SimpleGraph V := {
    Adj := fun x y => (x ∈ S ∧ f x = y) ∨ (y ∈ S ∧ f y = x)
    symm := by constructor; intro x y h; exact Or.symm h
    loopless := by
      constructor
      intro x h
      rcases h with ⟨hx, e⟩ | ⟨hx, e⟩ <;> exact (hf x hx).ne e.symm }
  refine ⟨H, ?_, noSquare H ?_, ?_⟩
  · intro x y h
    rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hf x hx
    · exact (hf y hy).symm
  · intro a b c d hab hcb hcd had hac hbd
    have step : ∀ x y, H.Adj x y → (f x = y ∧ r y < r x) ∨ (f y = x ∧ r x < r y) := by
      intro x y h
      rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact Or.inl ⟨rfl, hr x hx⟩
      · exact Or.inr ⟨rfl, hr y hy⟩
    have e₁ := step _ _ hab
    have e₂ := step _ _ hcb
    have e₃ := step _ _ hcd
    have e₄ := step _ _ had
    clear hab hcb hcd had step hr
    grind
  · let g : V → Sym2 V := fun x => s(x, f x)
    have inj : Set.InjOn g S := by
      intro x hx y hy e
      change s(x, f x) = s(y, f y) at e
      rcases Sym2.eq_iff.mp e with e | e
      · exact e.1
      · have h₁ := hr x hx
        have h₂ := hr y hy
        rw [e.2] at h₁
        rw [← e.1] at h₂
        exact False.elim ((lt_asymm h₁) h₂)
    rw [← inj.ncard_image]
    apply Set.ncard_mono
    rintro _ ⟨x, hx, rfl⟩
    exact H.mem_edgeSet.mpr (Or.inl ⟨hx, rfl⟩)

lemma sparse (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ G.support.ncard ≤ 2 * H.edgeSet.ncard := by
  let r : V → ℤ := fun x => ((Fintype.equivFin V x).val : ℤ)
  have ri : Function.Injective r := by
    intro x y e
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    dsimp only [r] at e
    exact_mod_cast e
  let f : V → V := fun x => if hx : x ∈ G.support then (G.mem_support.mp hx).choose else x
  have hf : ∀ x ∈ G.support, G.Adj x (f x) := by
    intro x hx
    simpa only [f, dif_pos hx] using (G.mem_support.mp hx).choose_spec
  let S := {x | x ∈ G.support ∧ r (f x) < r x}
  let T := {x | x ∈ G.support ∧ r x < r (f x)}
  have cover : G.support ⊆ S ∪ T := by
    intro x hx
    rcases lt_or_gt_of_ne (ri.ne (hf x hx).ne) with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl ⟨hx, h⟩
  have h := (Set.ncard_mono cover).trans (Set.ncard_union_le S T)
  obtain ⟨A, ha, fa, ca⟩ := descending G S f r (fun x hx => hf x hx.1) (fun _ hx => hx.2)
  obtain ⟨B, hb, fb, cb⟩ := descending G T f (fun x => -r x)
    (fun x hx => hf x hx.1) (fun _ hx => neg_lt_neg hx.2)
  rcases le_total A.edgeSet.ncard B.edgeSet.ncard with e | e
  · exact ⟨B, hb, fb, by omega⟩
  · exact ⟨A, ha, fa, by omega⟩

lemma dense (G : SimpleGraph V) (p : ℕ) [Fact p.Prime] (b : ℝ)
    (hn : G.support.ncard ≤ p * p) (hm : (p : ℝ) * b ≤ G.edgeSet.ncard) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧ b ≤ H.edgeSet.ncard := by
  have hc : Fintype.card G.support ≤ Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hn
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
  let L : V → ZMod p × ZMod p := fun x => if h : x ∈ G.support then j ⟨x,h⟩ else (0,0)
  have inj : Set.InjOn L G.support := by
    intro x hx y hy e
    simp only [L, dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (j.injective e)
  let col : Sym2 V → ZMod p := Sym2.lift
    ⟨fun x y => (L x).2 + (L y).2 - (L x).1 * (L y).1,
     by intro x y; dsimp only; rw [add_comm, mul_comm]⟩
  have bound : (univ : Finset (ZMod p)).card • b ≤ (G.edgeSet.toFinset.card : ℝ) := by
    rw [card_univ, ZMod.card, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
    exact hm
  obtain ⟨t, _, ht⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := G.edgeSet.toFinset) (t := univ) (f := col) (fun _ _ => mem_univ _) univ_nonempty bound
  let H := restrictEdges G (fun e => col e = t)
  refine ⟨H, fun _ _ h => h.1, noSquare H ?_, ?_⟩
  · intro a b' c d hab hcb hcd had hac hbd
    rcases alg (L a) (L b') (L c) (L d) t hab.2 hcb.2 hcd.2 had.2 with e | e
    · exact hac (inj hab.1.mem_support_left hcb.1.mem_support_left e)
    · exact hbd (inj hab.1.mem_support_right had.1.mem_support_right e)
  · apply ht.trans
    rw [Set.ncard_eq_toFinset_card']
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨hg,ht'⟩ := Finset.mem_filter.mp he
      exact Set.mem_toFinset.mpr (H.mem_edgeSet.mpr ⟨G.mem_edgeSet.mp (Set.mem_toFinset.mp hg),ht'⟩)

end E1008

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro V inst G
  let m : ℝ := G.edgeSet.ncard
  let x : ℝ := m ^ (1 / 3 : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  have sq : m ^ (2 / 3 : ℝ) = x ^ 2 := by
    unfold x
    rw [← Real.rpow_mul_natCast hm]
    norm_num
  change ∃ H ≤ G, (cycleGraph 4).Free H ∧ 1 / 2 * m ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ)
  rw [sq]
  by_cases h : x ^ 2 ≤ (G.support.ncard : ℝ)
  · obtain ⟨H, sub, free, card⟩ := E1008.sparse G
    have bound : (G.support.ncard : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by exact_mod_cast card
    exact ⟨H, sub, free, by linarith⟩
  have hpos : 1 ≤ m := by
    by_cases hz : G.edgeSet.ncard = 0
    · have hx : x = 0 := by simp [x, m, hz, Real.zero_rpow]
      exact False.elim (h (by rw [hx]; simp))
    · unfold m
      exact_mod_cast (show 1 ≤ G.edgeSet.ncard by omega)
  have hx : 1 ≤ x := Real.one_le_rpow hpos (by norm_num)
  have hn : 1 ≤ ⌊x⌋₊ := by
    exact Nat.floor_pos.mpr hx
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have lo : x ≤ (p : ℝ) := by
    apply (Nat.lt_floor_add_one x).le.trans
    exact_mod_cast hl
  have hi : (p : ℝ) ≤ 2 * x := by
    have hu' : (p : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hu
    linarith [Nat.floor_le (show 0 ≤ x by linarith)]
  apply E1008.dense G p
  · have hc : (G.support.ncard : ℝ) ≤ (p : ℝ) * p := by
      nlinarith [mul_self_le_mul_self (show 0 ≤ x by linarith) lo]
    exact_mod_cast hc
  · have cube : x ^ 3 = m := by
      unfold x
      rw [← Real.rpow_mul_natCast hm]
      norm_num
    change (p : ℝ) * (1 / 2 * x ^ 2) ≤ m
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg x)]
