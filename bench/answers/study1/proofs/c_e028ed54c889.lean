import FormalConjectures.ErdosProblems.«1008»

/-!
# Proof of Erdős Problem 1008

Every finite graph with `m` edges contains a `C_4`-free subgraph with at least
`(1 / 8) * m ^ (2 / 3)` edges.
-/

open SimpleGraph

namespace Submission

private lemma edgeSet_ncard_eq_card {V : Type}
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

private lemma card_filter_eq_ncard {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = {v : V | p v}.ncard := by
  have h : ({v : V | p v} : Set V) = (Finset.univ.filter p : Finset V) := by
    ext v; simp
  rw [h, Set.ncard_coe_finset]

private lemma adj_symm {V : Type} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.mem_edgeSet.mp (by rw [Sym2.eq_swap]; exact G.mem_edgeSet.mpr h)

private lemma eq_true_of_false_ne {b : Bool} (h : false ≠ b) : b = true := by
  cases b <;> simp_all

private lemma eq_false_of_true_ne {b : Bool} (h : true ≠ b) : b = false := by
  cases b <;> simp_all

private lemma cycle4_adj_01 : (cycleGraph 4).Adj 0 1 := by
  dsimp [cycleGraph]; decide

private lemma cycle4_adj_12 : (cycleGraph 4).Adj 1 2 := by
  dsimp [cycleGraph]; decide

private lemma cycle4_adj_23 : (cycleGraph 4).Adj 2 3 := by
  dsimp [cycleGraph]; decide

private lemma cycle4_adj_30 : (cycleGraph 4).Adj 3 0 := by
  dsimp [cycleGraph]; decide

private lemma cycle4_two_neighbors (i : Fin 4) :
    ∃ j k : Fin 4, j ≠ k ∧ (cycleGraph 4).Adj i j ∧ (cycleGraph 4).Adj i k := by
  fin_cases i
  · exact ⟨1, 3, by decide, cycle4_adj_01, by dsimp [cycleGraph]; decide⟩
  · exact ⟨0, 2, by decide, by dsimp [cycleGraph]; decide, cycle4_adj_12⟩
  · exact ⟨1, 3, by decide, by dsimp [cycleGraph]; decide, cycle4_adj_23⟩
  · exact ⟨2, 0, by decide, by dsimp [cycleGraph]; decide, cycle4_adj_30⟩

private lemma cycle4_free_bot {V : Type} : (cycleGraph 4).Free (⊥ : SimpleGraph V) := by
  rintro ⟨f⟩
  exact f.toHom.map_rel cycle4_adj_01

private lemma exists_c4_free_ge_nonisolated {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      {v : V | ∃ w, G.Adj v w}.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  let S : Finset V := Finset.univ.filter (fun v : V => ∃ w, G.Adj v w)
  let F : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter (fun E => (cycleGraph 4).Free (fromEdgeSet (E : Set (Sym2 V))))
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    rintro ⟨f⟩
    have h := f.toHom.map_rel cycle4_adj_01
    rw [fromEdgeSet_adj] at h
    exact (by simp : s(f 0, f 1) ∉ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) h.1
  obtain ⟨E, hE_mem, hE_max⟩ := Finset.exists_max_image F Finset.card hFne
  have hE_sub : E ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE_mem).1
  have hE_free : (cycleGraph 4).Free (fromEdgeSet (E : Set (Sym2 V))) :=
    (Finset.mem_filter.mp hE_mem).2
  let H : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    have hmem : s(u, v) ∈ G.edgeFinset := hE_sub huv.1
    exact G.mem_edgeSet.mp (G.mem_edgeFinset.mp hmem)
  have hdeg : ∀ v ∈ S, 1 ≤ H.degree v := by
    intro v hv
    by_contra hlt
    have hdeg0 : H.degree v = 0 := by omega
    have hno : ∀ x, ¬ H.Adj v x := by
      intro x hx
      have hmem : x ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v x).mpr hx
      have hemp : H.neighborFinset v = ∅ := Finset.card_eq_zero.mp hdeg0
      rw [hemp] at hmem
      simp at hmem
    obtain ⟨w, hvw⟩ := (Finset.mem_filter.mp hv).2
    have hne : v ≠ w := G.ne_of_adj hvw
    have he_not : s(v, w) ∉ E := by
      intro hmem
      exact hno w ((fromEdgeSet_adj _).mpr ⟨hmem, hne⟩)
    let E' : Finset (Sym2 V) := insert s(v, w) E
    have hE'_sub : E' ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heE
      · exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hvw)
      · exact hE_sub heE
    let H' : SimpleGraph V := fromEdgeSet (E' : Set (Sym2 V))
    have hH'_free : (cycleGraph 4).Free H' := by
      rintro ⟨f⟩
      have hnotv : ∀ i : Fin 4, f i ≠ v := by
        intro i hi
        obtain ⟨j, k, hjk, hij, hik⟩ := cycle4_two_neighbors i
        have hadj_j : H'.Adj v (f j) := by rw [← hi]; exact f.toHom.map_rel hij
        have hadj_k : H'.Adj v (f k) := by rw [← hi]; exact f.toHom.map_rel hik
        have huniq : ∀ x, H'.Adj v x → x = w := by
          intro x hx
          rw [fromEdgeSet_adj] at hx
          rcases Finset.mem_insert.mp hx.1 with heq | hmemE
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, rfl⟩ | ⟨hvw', _⟩
            · rfl
            · exact absurd hvw' hne
          · exact absurd ((fromEdgeSet_adj _).mpr ⟨hmemE, hx.2⟩) (hno x)
        have hfj : f j = w := huniq (f j) hadj_j
        have hfk : f k = w := huniq (f k) hadj_k
        exact hjk (f.injective (hfj.trans hfk.symm))
      apply hE_free
      refine ⟨⟨⟨fun i => f i, ?_⟩, f.injective⟩⟩
      intro a b hab
      have h' : H'.Adj (f a) (f b) := f.toHom.map_rel hab
      rw [fromEdgeSet_adj] at h' ⊢
      refine ⟨?_, h'.2⟩
      rcases Finset.mem_insert.mp h'.1 with heq | hmemE
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact absurd ha (hnotv a)
        · exact absurd hb (hnotv b)
      · exact hmemE
    have hE'_mem : E' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'_sub, hH'_free⟩
    have hle := hE_max E' hE'_mem
    simp [E', he_not] at hle
  refine ⟨H, hHG, hE_free, ?_⟩
  rw [← card_filter_eq_ncard (p := fun v => ∃ w, G.Adj v w)]
  change S.card ≤ 2 * H.edgeSet.ncard
  have h1 : S.card ≤ ∑ v ∈ S, H.degree v := by
    calc S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, H.degree v := Finset.sum_le_sum hdeg
  have h2 : ∑ v ∈ S, H.degree v ≤ ∑ v : V, H.degree v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h3 : ∑ v : V, H.degree v = 2 * H.edgeSet.ncard := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges H]
    congr 1
    exact (@edgeSet_ncard_eq_card _ H H.fintypeEdgeSet).symm
  omega

private lemma exists_bipartite_subgraph {V : Type} [Fintype V]
    (G : SimpleGraph V) :
    ∃ col : V → Bool, ∃ G' ≤ G,
      (∀ u v, G'.Adj u v → col u ≠ col v) ∧
      G.edgeSet.ncard ≤ 2 * G'.edgeSet.ncard := by
  classical
  let cross (c : V → Bool) : Sym2 V → Prop :=
    Sym2.lift ⟨fun u v => c u ≠ c v, fun _ _ => propext ne_comm⟩
  let E (c : V → Bool) : Finset (Sym2 V) := G.edgeFinset.filter (fun e => cross c e)
  have hpair : ∀ e ∈ G.edgeFinset,
      2 * (Finset.univ.filter (fun c : V → Bool => cross c e)).card = Fintype.card (V → Bool) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))
      let A := Finset.univ.filter (fun c : V → Bool => c u ≠ c v)
      let B := Finset.univ.filter (fun c : V → Bool => ¬ (c u ≠ c v))
      have hcard_eq : A.card = B.card := by
        refine Finset.card_bij (fun c _ => Function.update c u (!c u)) ?_ ?_ ?_
        · intro c hc
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          simp only [Function.update, dif_neg huv.symm]
          cases hcu : c u <;> cases hcv : c v <;> simp_all
        · intro c₁ _ c₂ _ heq
          funext x
          by_cases hx : x = u
          · subst hx
            have := congr_fun heq x
            simp only [Function.update] at this
            cases h1 : c₁ x <;> cases h2 : c₂ x <;> simp_all
          · have := congr_fun heq x
            simpa [Function.update, hx] using this
        · intro c hc
          refine ⟨Function.update c u (!c u), ?_, ?_⟩
          · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            simp only [Function.update, dif_neg huv.symm]
            cases hcu : c u <;> cases hcv : c v <;> simp_all
          · funext x
            by_cases hx : x = u
            · subst hx; simp [Function.update]
            · simp [Function.update, hx]
      have hsum : A.card + B.card = Fintype.card (V → Bool) := by
        simp only [A, B, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ c : V → Bool,
            (if c u ≠ c v then 1 else 0) + (if ¬ (c u ≠ c v) then 1 else 0) = 1 := by
          intro c; by_cases h : c u ≠ c v <;> simp [h]
        rw [Finset.sum_congr rfl (fun c _ => h1 c)]
        simp
      have hA : Finset.univ.filter (fun c : V → Bool => cross c s(u, v)) = A :=
        Finset.filter_congr (fun c _ => by simp [cross])
      rw [hA]
      omega
  have hsum : 2 * ∑ c : V → Bool, (E c).card = G.edgeFinset.card * Fintype.card (V → Bool) := by
    calc 2 * ∑ c : V → Bool, (E c).card
        = 2 * ∑ c : V → Bool, ∑ e ∈ G.edgeFinset, if cross c e then 1 else 0 := by
          simp_rw [E, Finset.card_filter]
      _ = 2 * ∑ e ∈ G.edgeFinset, ∑ c : V → Bool, if cross c e then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ e ∈ G.edgeFinset, 2 * (Finset.univ.filter (fun c : V → Bool => cross c e)).card := by
          rw [Finset.mul_sum]
          congr 1; ext e
          rw [Finset.card_filter]
      _ = ∑ _e ∈ G.edgeFinset, Fintype.card (V → Bool) := Finset.sum_congr rfl hpair
      _ = G.edgeFinset.card * Fintype.card (V → Bool) := by simp
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image Finset.univ (fun c => (E c).card) hne
  have hle : G.edgeFinset.card ≤ 2 * (E c₀).card := by
    have h1 : ∑ c : V → Bool, (E c).card ≤ Fintype.card (V → Bool) * (E c₀).card := by
      calc ∑ c : V → Bool, (E c).card
          ≤ ∑ _c : V → Bool, (E c₀).card :=
            Finset.sum_le_sum (fun c _ => hc₀_max c (Finset.mem_univ c))
        _ = Fintype.card (V → Bool) * (E c₀).card := by simp
    have h2 : G.edgeFinset.card * Fintype.card (V → Bool) ≤
        (2 * (E c₀).card) * Fintype.card (V → Bool) := by
      linarith
    exact Nat.le_of_mul_le_mul_right h2 Fintype.card_pos
  let G' : SimpleGraph V := fromEdgeSet (E c₀ : Set (Sym2 V))
  have hG'_sub : G' ≤ G := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    exact G.mem_edgeSet.mp (G.mem_edgeFinset.mp (Finset.mem_filter.mp huv.1).1)
  have hG'_bip : ∀ u v, G'.Adj u v → c₀ u ≠ c₀ v := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    exact (Finset.mem_filter.mp huv.1).2
  have hG'_edges : G'.edgeFinset = E c₀ := by
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, fromEdgeSet_adj]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        exact G.ne_of_adj (G.mem_edgeSet.mp (G.mem_edgeFinset.mp (Finset.mem_filter.mp h).1))
  refine ⟨c₀, G', hG'_sub, hG'_bip, ?_⟩
  rw [edgeSet_ncard_eq_card G, edgeSet_ncard_eq_card G', hG'_edges]
  exact hle

private lemma exists_c4_free_of_bipartite {V : Type} [Fintype V]
    (G G' : SimpleGraph V) (hG' : G' ≤ G) (col : V → Bool)
    (hbip : ∀ u v, G'.Adj u v → col u ≠ col v)
    (p : ℕ) (hp : p.Prime)
    (hcard : {v : V | ∃ w, G.Adj v w}.ncard ≤ p ^ 2) :
    ∃ H ≤ G', (cycleGraph 4).Free H ∧ G'.edgeSet.ncard ≤ p * H.edgeSet.ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset V := Finset.univ.filter (fun v : V => ∃ w, G.Adj v w)
  have hcard' : S.card ≤ p ^ 2 := by rwa [card_filter_eq_ncard]
  obtain ⟨coord, hcoord_inj⟩ :
      ∃ coord : V → ZMod p × ZMod p, ∀ u ∈ S, ∀ v ∈ S, coord u = coord v → u = v := by
    have hS_card : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
    have hZ_card : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, sq]
    let eS : {v : V // v ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq hS_card
    let eZ : (ZMod p × ZMod p) ≃ Fin (p ^ 2) := Fintype.equivFinOfCardEq hZ_card
    refine ⟨fun v => if hv : v ∈ S then eZ.symm (Fin.castLE hcard' (eS ⟨v, hv⟩)) else (0, 0), ?_⟩
    intro u hu v hv heq
    simp only [dif_pos hu, dif_pos hv] at heq
    have h1 := eZ.symm.injective heq
    have h2 := Fin.castLE_injective hcard' h1
    have h3 := eS.injective h2
    exact congrArg Subtype.val h3
  let edgeColor (u v : V) : ZMod p :=
    if col u = false ∧ col v = true then
      (coord u).2 * (coord v).2 - (coord u).1 - (coord v).1
    else if col u = true ∧ col v = false then
      (coord v).2 * (coord u).2 - (coord v).1 - (coord u).1
    else 0
  have hedgeColor_symm : ∀ u v, edgeColor u v = edgeColor v u := by
    intro u v
    dsimp [edgeColor]
    cases col u <;> cases col v <;> simp
  let χ : Sym2 V → ZMod p := Sym2.lift ⟨edgeColor, hedgeColor_symm⟩
  let H (k : ZMod p) : SimpleGraph V :=
    fromEdgeSet ((G'.edgeFinset.filter (fun e => χ e = k)) : Set (Sym2 V))
  have hH_sub : ∀ k, H k ≤ G' := by
    intro k u v huv
    rw [fromEdgeSet_adj] at huv
    exact G'.mem_edgeSet.mp (G'.mem_edgeFinset.mp (Finset.mem_filter.mp huv.1).1)
  have hH_col : ∀ k u v, (H k).Adj u v → edgeColor u v = k := by
    intro k u v huv
    rw [fromEdgeSet_adj] at huv
    exact (Finset.mem_filter.mp huv.1).2
  have hH_edges : ∀ k : ZMod p, (H k).edgeFinset = G'.edgeFinset.filter (fun e => χ e = k) := by
    intro k
    ext e
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, fromEdgeSet_adj]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        exact G'.ne_of_adj (G'.mem_edgeSet.mp (G'.mem_edgeFinset.mp (Finset.mem_filter.mp h).1))
  have hsum : ∑ k : ZMod p, (H k).edgeFinset.card = G'.edgeFinset.card := by
    simp_rw [hH_edges, Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ (fun k => (H k).edgeFinset.card) hne
  have hcard_le : G'.edgeFinset.card ≤ p * (H k₀).edgeFinset.card := by
    calc G'.edgeFinset.card
        = ∑ k : ZMod p, (H k).edgeFinset.card := hsum.symm
      _ ≤ ∑ _k : ZMod p, (H k₀).edgeFinset.card :=
          Finset.sum_le_sum (fun k _ => hk₀_max k (Finset.mem_univ k))
      _ = Fintype.card (ZMod p) * (H k₀).edgeFinset.card := by simp
      _ = p * (H k₀).edgeFinset.card := by rw [ZMod.card]
  have hfree : (cycleGraph 4).Free (H k₀) := by
    rintro ⟨f⟩
    have h01 : (H k₀).Adj (f 0) (f 1) := f.toHom.map_rel cycle4_adj_01
    have h12 : (H k₀).Adj (f 1) (f 2) := f.toHom.map_rel cycle4_adj_12
    have h23 : (H k₀).Adj (f 2) (f 3) := f.toHom.map_rel cycle4_adj_23
    have h30 : (H k₀).Adj (f 3) (f 0) := f.toHom.map_rel cycle4_adj_30
    have hmemS : ∀ u v, (H k₀).Adj u v → u ∈ S ∧ v ∈ S := by
      intro u v huv
      have hGuv : G.Adj u v := hG' (hH_sub k₀ huv)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, hGuv⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, adj_symm G hGuv⟩⟩
    have hcore : ∀ a₁ a₂ b₁ b₂ : V,
        a₁ ∈ S → a₂ ∈ S → b₁ ∈ S → b₂ ∈ S →
        a₁ ≠ a₂ → b₁ ≠ b₂ →
        col a₁ = false → col a₂ = false → col b₁ = true → col b₂ = true →
        (H k₀).Adj a₁ b₁ → (H k₀).Adj a₁ b₂ → (H k₀).Adj a₂ b₁ → (H k₀).Adj a₂ b₂ →
        False := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hnea hneb hca₁ hca₂ hcb₁ hcb₂ h11 h12 h21 h22
      have e11 : (coord a₁).2 * (coord b₁).2 - (coord a₁).1 - (coord b₁).1 = k₀ := by
        have := hH_col k₀ a₁ b₁ h11
        simpa only [edgeColor, hca₁, hcb₁, and_self, ite_true] using this
      have e12 : (coord a₁).2 * (coord b₂).2 - (coord a₁).1 - (coord b₂).1 = k₀ := by
        have := hH_col k₀ a₁ b₂ h12
        simpa only [edgeColor, hca₁, hcb₂, and_self, ite_true] using this
      have e21 : (coord a₂).2 * (coord b₁).2 - (coord a₂).1 - (coord b₁).1 = k₀ := by
        have := hH_col k₀ a₂ b₁ h21
        simpa only [edgeColor, hca₂, hcb₁, and_self, ite_true] using this
      have e22 : (coord a₂).2 * (coord b₂).2 - (coord a₂).1 - (coord b₂).1 = k₀ := by
        have := hH_col k₀ a₂ b₂ h22
        simpa only [edgeColor, hca₂, hcb₂, and_self, ite_true] using this
      have hmul : ((coord a₁).2 - (coord a₂).2) * ((coord b₁).2 - (coord b₂).2) = 0 := by
        calc ((coord a₁).2 - (coord a₂).2) * ((coord b₁).2 - (coord b₂).2)
            = ((coord a₁).2 * (coord b₁).2 - (coord a₁).1 - (coord b₁).1)
              - ((coord a₁).2 * (coord b₂).2 - (coord a₁).1 - (coord b₂).1)
              - ((coord a₂).2 * (coord b₁).2 - (coord a₂).1 - (coord b₁).1)
              + ((coord a₂).2 * (coord b₂).2 - (coord a₂).1 - (coord b₂).1) := by ring
          _ = k₀ - k₀ - k₀ + k₀ := by rw [e11, e12, e21, e22]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hmul with hs | hu
      · have hs' : (coord a₁).2 = (coord a₂).2 := sub_eq_zero.mp hs
        have hr' : (coord a₁).1 = (coord a₂).1 := by
          linear_combination -e11 + e21 + (coord b₁).2 * hs'
        exact hnea (hcoord_inj a₁ ha₁ a₂ ha₂ (Prod.ext hr' hs'))
      · have hu' : (coord b₁).2 = (coord b₂).2 := sub_eq_zero.mp hu
        have ht' : (coord b₁).1 = (coord b₂).1 := by
          linear_combination -e11 + e12 + (coord a₁).2 * hu'
        exact hneb (hcoord_inj b₁ hb₁ b₂ hb₂ (Prod.ext ht' hu'))
    have h0S : f 0 ∈ S := (hmemS _ _ h01).1
    have h1S : f 1 ∈ S := (hmemS _ _ h01).2
    have h2S : f 2 ∈ S := (hmemS _ _ h12).2
    have h3S : f 3 ∈ S := (hmemS _ _ h23).2
    have hne02 : f 0 ≠ f 2 := fun h => by have := f.injective h; exact absurd this (by decide)
    have hne13 : f 1 ≠ f 3 := fun h => by have := f.injective h; exact absurd this (by decide)
    have hc01 : col (f 0) ≠ col (f 1) := hbip _ _ (hH_sub k₀ h01)
    have hc12 : col (f 1) ≠ col (f 2) := hbip _ _ (hH_sub k₀ h12)
    have hc23 : col (f 2) ≠ col (f 3) := hbip _ _ (hH_sub k₀ h23)
    cases hc0 : col (f 0)
    · have hc1 : col (f 1) = true := eq_true_of_false_ne (hc0 ▸ hc01)
      have hc2 : col (f 2) = false := eq_false_of_true_ne (hc1 ▸ hc12)
      have hc3 : col (f 3) = true := eq_true_of_false_ne (hc2 ▸ hc23)
      exact hcore (f 0) (f 2) (f 1) (f 3) h0S h2S h1S h3S hne02 hne13
        hc0 hc2 hc1 hc3 h01 (adj_symm (H k₀) h30) (adj_symm (H k₀) h12) h23
    · have hc1 : col (f 1) = false := eq_false_of_true_ne (hc0 ▸ hc01)
      have hc2 : col (f 2) = true := eq_true_of_false_ne (hc1 ▸ hc12)
      have hc3 : col (f 3) = false := eq_false_of_true_ne (hc2 ▸ hc23)
      exact hcore (f 1) (f 3) (f 0) (f 2) h1S h3S h0S h2S hne13 hne02
        hc1 hc3 hc0 hc2 (adj_symm (H k₀) h01) h12 h30 (adj_symm (H k₀) h23)
  refine ⟨H k₀, hH_sub k₀, hfree, ?_⟩
  rw [edgeSet_ncard_eq_card G', edgeSet_ncard_eq_card (H k₀)]
  exact hcard_le

theorem result : type_of% @Erdos1008.erdos_1008 := by
  refine ⟨(1 / 8 : ℝ), by norm_num, ?_⟩
  intro V _ G
  classical
  set m : ℕ := G.edgeSet.ncard with hm_def
  by_cases hm0 : m = 0
  · refine ⟨⊥, bot_le, cycle4_free_bot, ?_⟩
    rw [hm0]
    simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  set n : ℕ := {v : V | ∃ w, G.Adj v w}.ncard with hn_def
  have hrpow3 : ((m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (m : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    have h : (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (2 : ℕ) := by norm_num
    rw [h, Real.rpow_natCast]
  by_cases hcase : m ^ 2 ≤ n ^ 3
  · obtain ⟨H, hHG, hfree, hcard⟩ := exists_c4_free_ge_nonisolated G
    refine ⟨H, hHG, hfree, ?_⟩
    set h : ℕ := H.edgeSet.ncard
    have hn_le : n ≤ 2 * h := hcard
    have hpow : ((1 / 8 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (h : ℝ) ^ 3 := by
      rw [mul_pow, hrpow3]
      have hnat : m ^ 2 ≤ 512 * h ^ 3 := by
        have h1 : n ^ 3 ≤ (2 * h) ^ 3 := Nat.pow_le_pow_left hn_le 3
        have h2 : (2 * h) ^ 3 = 8 * h ^ 3 := by ring
        omega
      have hreal : (m : ℝ) ^ 2 ≤ 512 * (h : ℝ) ^ 3 := by exact_mod_cast hnat
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Nat.cast_nonneg h) hpow
  · have hcase' : n ^ 3 < m ^ 2 := Nat.lt_of_not_ge hcase
    have hn_pos : 1 ≤ n := by
      let S : Finset V := Finset.univ.filter (fun v : V => ∃ w, G.Adj v w)
      have hG_pos : 0 < G.edgeFinset.card := by
        rw [← edgeSet_ncard_eq_card]; exact hm_pos
      obtain ⟨e, he⟩ := Finset.card_pos.mp hG_pos
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, v, huv⟩
        have hScard : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
        rw [hn_def, ← card_filter_eq_ncard]
        exact hScard
    let k : ℕ := Nat.sqrt n + 1
    obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (Nat.succ_ne_zero _)
    have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have hn_le_p2 : n ≤ p ^ 2 := by
      have h1 : n < k * k := Nat.lt_succ_sqrt n
      have h2 : k * k ≤ p * p := Nat.mul_le_mul (le_of_lt hkp) (le_of_lt hkp)
      rw [sq]
      omega
    have hp6 : p ^ 6 ≤ 4096 * m ^ 2 := by
      have hp_le : p ≤ 4 * Nat.sqrt n := by omega
      have hp2_le : p ^ 2 ≤ 16 * n := by
        have h1 : p ^ 2 ≤ (4 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hp_le 2
        have h2 : (4 * Nat.sqrt n) ^ 2 = 16 * (Nat.sqrt n * Nat.sqrt n) := by ring
        have h3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
        omega
      have h1 : (p ^ 2) ^ 3 ≤ (16 * n) ^ 3 := Nat.pow_le_pow_left hp2_le 3
      have h2 : (p ^ 2) ^ 3 = p ^ 6 := by ring
      have h3 : (16 * n) ^ 3 = 4096 * n ^ 3 := by ring
      omega
    obtain ⟨col, G', hG'G, hbip, hG'card⟩ := exists_bipartite_subgraph G
    obtain ⟨H, hHG', hfree, hHcard⟩ := exists_c4_free_of_bipartite G G' hG'G col hbip p hp hn_le_p2
    refine ⟨H, le_trans hHG' hG'G, hfree, ?_⟩
    set h : ℕ := H.edgeSet.ncard
    have hm_le : m ≤ 2 * p * h := by
      have : m ≤ 2 * (p * h) := le_trans hG'card (Nat.mul_le_mul_left 2 hHcard)
      linarith
    have hnat4 : m ^ 4 ≤ 262144 * h ^ 6 := by
      have h1 : m ^ 6 ≤ (2 * p * h) ^ 6 := Nat.pow_le_pow_left hm_le 6
      have h2 : (2 * p * h) ^ 6 = 64 * p ^ 6 * h ^ 6 := by ring
      have h3 : 64 * p ^ 6 * h ^ 6 ≤ 64 * (4096 * m ^ 2) * h ^ 6 := by
        have := Nat.mul_le_mul_left 64 hp6
        exact Nat.mul_le_mul_right (h ^ 6) this
      have h4 : m ^ 4 * m ^ 2 ≤ (262144 * h ^ 6) * m ^ 2 := by
        calc m ^ 4 * m ^ 2 = m ^ 6 := by ring
          _ ≤ 64 * (4096 * m ^ 2) * h ^ 6 := by linarith
          _ = (262144 * h ^ 6) * m ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right h4 (by positivity)
    have hrpow6 : ((m : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) = (m : ℝ) ^ (4 : ℕ) := by
      calc ((m : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ)
          = (((m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ)) ^ (2 : ℕ) := by ring
        _ = ((m : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [hrpow3]
        _ = (m : ℝ) ^ (4 : ℕ) := by ring
    have hpow : ((1 / 8 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 6 ≤ (h : ℝ) ^ 6 := by
      rw [mul_pow, hrpow6]
      have hreal : (m : ℝ) ^ 4 ≤ 262144 * (h : ℝ) ^ 6 := by exact_mod_cast hnat4
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (Nat.cast_nonneg h) hpow

end Submission
