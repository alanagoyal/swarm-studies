import FormalConjectures.ErdosProblems.«1008»

/-! A finite-field edge coloring and a least-neighbor subgraph for Erdős problem 1008. -/

open SimpleGraph

private def edgeColor {F V : Type*} [Field F] (f : V → F × F) (a b : V) : F :=
  (f a).2 + (f b).2 - (f a).1 * (f b).1

private theorem color_collision {F V : Type*} [Field F] (f : V → F × F)
    (a b c d : V) (t : F)
    (hab : edgeColor f a b = t) (hcb : edgeColor f c b = t)
    (had : edgeColor f a d = t) (hcd : edgeColor f c d = t) :
    f a = f c ∨ f b = f d := by
  unfold edgeColor at *
  have hz : ((f a).1 - (f c).1) * ((f b).1 - (f d).1) = 0 := by
    linear_combination -hab + hcb + had - hcd
  rcases mul_eq_zero.mp hz with h | h
  · left
    have hx := sub_eq_zero.mp h
    exact Prod.ext hx (by rw [hx] at hab; linear_combination hab - hcb)
  · right
    have hx := sub_eq_zero.mp h
    exact Prod.ext hx (by rw [hx] at hab; linear_combination hab - had)

private def layer {V F : Type*} [Field F] (G : SimpleGraph V) (f : V → F × F)
    (t : F) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ edgeColor f a b = t
  symm := by
    constructor
    rintro a b ⟨h,e⟩
    refine ⟨h.symm, ?_⟩
    unfold edgeColor at e ⊢
    rwa [add_comm (f b).2 (f a).2, mul_comm (f b).1 (f a).1]
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem layerFree {V F : Type*} [Field F] (G : SimpleGraph V)
    (f : V → F × F) (hf : Set.InjOn f G.support) (t : F) :
    (cycleGraph 4).Free (layer G f t) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have h21 := g.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide)
  have h03 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
  have h23 := g.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  rcases color_collision f _ _ _ _ t h01.2 h21.2 h03.2 h23.2 with h | h
  · have eq := hf (show g 0 ∈ G.support from ⟨_,h01.1⟩)
        (show g 2 ∈ G.support from ⟨_,h21.1⟩) h
    exact (by decide : (0 : Fin 4) ≠ 2) (g.injective eq)
  · have eq := hf (show g 1 ∈ G.support from ⟨_,h01.1.symm⟩)
        (show g 3 ∈ G.support from ⟨_,h03.1.symm⟩) h
    exact (by decide : (1 : Fin 4) ≠ 3) (g.injective eq)

private theorem count_layers {V F : Type*} [Fintype V] [Field F] [Fintype F]
    (G : SimpleGraph V) (f : V → F × F) (k : ℕ)
    (hk : ∀ t, (layer G f t).edgeSet.ncard ≤ k) :
    G.edgeSet.ncard ≤ Fintype.card F * k := by
  classical
  have hs : G.edgeSet.toFinset ⊆ Finset.univ.biUnion
      (fun t : F => (layer G f t).edgeSet.toFinset) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hab
      apply Finset.mem_biUnion.mpr
      refine ⟨edgeColor f a b, Finset.mem_univ _, ?_⟩
      apply Set.mem_toFinset.mpr
      have he : s(a,b) ∈ G.edgeSet := Set.mem_toFinset.mp hab
      exact ⟨he, rfl⟩
  rw [Set.ncard_eq_toFinset_card']
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _t : F, k := Finset.sum_le_sum fun t _ => by
      simpa only [Set.ncard_eq_toFinset_card'] using hk t
    _ = _ := by simp

private def thin {V : Type*} [LinearOrder V] (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((∀ w, G.Adj u w → v ≤ w) ∨ (∀ w, G.Adj v w → u ≤ w))
  symm := by constructor; rintro a b ⟨h,h'⟩; exact ⟨h.symm,h'.symm⟩
  loopless := by first | exact ⟨fun u h => h.1.ne rfl⟩ | exact fun u h => h.1.ne rfl

private theorem thinFree {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    (cycleGraph 4).Free (thin G) := by
  rintro ⟨g⟩
  have h01 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have h21 := g.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide)
  have h03 := g.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
  have h23 := g.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  have hn02 : g 0 ≠ g 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (g.injective h)
  have hn13 : g 1 ≠ g 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (g.injective h)
  have corner {a b c d : V} (hab : (thin G).Adj a b) (had : G.Adj a d)
      (hbc : G.Adj b c) (hca : c < a) (hdb : d < b) : False := by
    rcases hab.2 with h | h
    · exact hdb.not_ge (h _ had)
    · exact hca.not_ge (h _ hbc)
  rcases lt_or_gt_of_ne hn02 with ha | ha <;> rcases lt_or_gt_of_ne hn13 with hb | hb
  · exact corner h23 h21.1 h03.1.symm ha hb
  · exact corner h21 h23.1 h01.1.symm ha hb
  · exact corner h03 h01.1 h23.1.symm ha hb
  · exact corner h01 h03.1 h21.1.symm ha hb

private theorem thinSupport {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) :
    G.support ⊆ (thin G).support := by
  classical
  intro a ha
  let s := Finset.univ.filter (G.Adj a)
  obtain ⟨b,hb⟩ := ha
  have hs : s.Nonempty := ⟨b, by simpa [s] using hb⟩
  have hm : G.Adj a (s.min' hs) := by simpa [s] using s.min'_mem hs
  exact ⟨s.min' hs, hm, Or.inl (fun w hw => s.min'_le _ (by simpa [s] using hw))⟩

private theorem support_card_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.support.ncard ≤ 2 * G.edgeSet.ncard := by
  classical
  have hs : G.support.toFinset ⊆ G.edgeSet.toFinset.biUnion Sym2.toFinset := by
    intro a ha
    obtain ⟨b,hb⟩ := Set.mem_toFinset.mp ha
    exact Finset.mem_biUnion.mpr ⟨s(a,b), Set.mem_toFinset.mpr hb, by simp⟩
  have h2 (e : Sym2 V) : e.toFinset.card ≤ 2 := by
    rw [Sym2.card_toFinset]
    split <;> decide
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  calc
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ G.edgeSet.toFinset, 2 := Finset.sum_le_sum (fun e _ => h2 e)
    _ = _ := by simp [Nat.mul_comm]

private theorem label_grid {V : Type} [Fintype V] (s : Set V) (p : ℕ) [Fact p.Prime]
    (h : s.ncard ≤ p*p) : ∃ f : V → ZMod p × ZMod p, Set.InjOn f s := by
  classical
  have hc : Fintype.card s ≤ Fintype.card (ZMod p × ZMod p) := by
    rw [Fintype.card_prod, ZMod.card]
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using h
  obtain ⟨g⟩ : Nonempty (s ↪ ZMod p × ZMod p) :=
    Function.Embedding.nonempty_of_card_le hc
  let f (a : V) : ZMod p × ZMod p := if h : a ∈ s then g ⟨a,h⟩ else (0,0)
  refine ⟨f, ?_⟩
  intro a ha b hb eq
  simp only [f, dif_pos ha, dif_pos hb] at eq
  exact congrArg Subtype.val (g.injective eq)

private theorem best {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      ∀ J ≤ G, (cycleGraph 4).Free J → J.edgeSet.ncard ≤ H.edgeSet.ncard := by
  classical
  let S := Finset.univ.filter fun H : SimpleGraph V => H ≤ G ∧ (cycleGraph 4).Free H
  have hempty : (cycleGraph 4).Free (⊥ : SimpleGraph V) := by
    rintro ⟨g⟩
    exact g.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, hempty⟩⟩
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image S (fun J => J.edgeSet.ncard) hS
  obtain ⟨hHG,hfree⟩ := (Finset.mem_filter.mp hH).2
  exact ⟨H,hHG,hfree, fun J hJ hf => hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ,hf⟩)⟩

private theorem real_bound (m k : ℕ) (h : m^2 ≤ (2*k)^3) :
    (1 / 2 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) ≤ k := by
  have h' : (m : ℝ)^2 ≤ (2*(k : ℝ))^3 := by exact_mod_cast h
  have ht := Real.rpow_le_rpow (by positivity : 0 ≤ (m : ℝ)^2) h' (by norm_num : (0:ℝ) ≤ 1/3)
  rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_natCast (2*(k : ℝ)) 3,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at ht
  norm_num at ht
  linarith

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  refine ⟨1/2, by norm_num, ?_⟩
  intro V inst G
  classical
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨H,hHG,hfree,hmax⟩ := best G
  refine ⟨H,hHG,hfree, real_bound _ _ ?_⟩
  let n := G.support.ncard
  let k := H.edgeSet.ncard
  have hn : n ≤ 2*k := calc
    G.support.ncard ≤ (thin G).support.ncard := Set.ncard_le_ncard (thinSupport G)
    _ ≤ 2*(thin G).edgeSet.ncard := support_card_bound _
    _ ≤ 2*k := Nat.mul_le_mul_left _ (hmax (thin G) (fun _ _ h => h.1) (thinFree G))
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 n.sqrt) (by omega)
  letI : Fact p.Prime := ⟨hp⟩
  have hgrid : n ≤ p*p := Nat.le_of_lt (Nat.sqrt_lt.mp (by omega))
  obtain ⟨f,hf⟩ := label_grid G.support p hgrid
  have hm : G.edgeSet.ncard ≤ p*k := by
    simpa only [ZMod.card] using count_layers G f k (fun t =>
      hmax (layer G f t) (fun _ _ h => h.1) (layerFree G f hf t))
  change G.edgeSet.ncard ^ 2 ≤ (2*k)^3
  by_cases hk : k = 0
  · simp_all
  have hsq : (max 1 n.sqrt)^2 ≤ 2*k := by
    rcases le_total n.sqrt 1 with h | h
    · rw [max_eq_left h]; omega
    · rw [max_eq_right h]; exact (Nat.sqrt_le' n).trans hn
  calc
    _ ≤ (p*k)^2 := Nat.pow_le_pow_left hm 2
    _ ≤ ((2 * max 1 n.sqrt)*k)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hhi) 2
    _ = 4*k^2*(max 1 n.sqrt)^2 := by ring
    _ ≤ 4*k^2*(2*k) := Nat.mul_le_mul_left _ hsq
    _ = _ := by ring
