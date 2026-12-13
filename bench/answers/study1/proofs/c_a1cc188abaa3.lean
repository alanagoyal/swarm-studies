import FormalConjectures.ErdosProblems.«1008»
import Mathlib.NumberTheory.Bertrand
/-! A finite-field edge coloring and a maximal four-cycle-free subgraph. -/

open SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 1500000
namespace Submission
private theorem leaf_free {V : Type} {H : SimpleGraph V} (hH : (cycleGraph 4).Free H)
    {v w : V} (hv : v ∉ H.support) : (cycleGraph 4).Free (H ⊔ edge v w) := by
  rintro ⟨f⟩
  have at_v {x : V} (h : (H ⊔ edge v w).Adj v x) : x = w := by
    rcases h with h | h
    · exact (hv h.mem_support_left).elim
    · rcases (edge_adj ..).mp h with ⟨h, hn⟩
      grind
  have avoid (i : Fin 4) : f.toHom i ≠ v := by
    intro he
    have h₁ : (cycleGraph 4).Adj i (i+1) := by fin_cases i <;> decide
    have h₂ : (cycleGraph 4).Adj i (i-1) := by fin_cases i <;> decide
    have hne : i+1 ≠ i-1 := by fin_cases i <;> decide
    have e₁ := f.toHom.map_adj h₁
    have e₂ := f.toHom.map_adj h₂
    rw [he] at e₁ e₂
    exact hne (f.injective ((at_v e₁).trans (at_v e₂).symm))
  apply hH
  refine ⟨⟨⟨f.toHom, ?_⟩, f.injective⟩⟩
  intro a b hab
  rcases f.toHom.map_adj hab with hh | hh
  · exact hh
  · have := (edge_adj ..).mp hh
    have := avoid a
    have := avoid b
    tauto

private theorem edgeCount {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [edgeFinset_card, Set.ncard_eq_toFinset_card]
  simp

private theorem support_bound {V : Type} [Fintype V] (G H : SimpleGraph V)
    (hle : H ≤ G) (hf : (cycleGraph 4).Free H)
    (hm : ∀ K ≤ G, (cycleGraph 4).Free K → K.edgeSet.ncard ≤ H.edgeSet.ncard) :
    G.support.ncard ≤ 2 * H.edgeSet.ncard := by
  classical
  have hsub : G.support ⊆ H.support := by
    intro v hv
    by_contra h
    obtain ⟨w, hw⟩ := G.mem_support.mp hv
    have hn : ¬ H.Adj v w := fun a => h a.mem_support_left
    have hk : H ⊔ edge v w ≤ G := by
      apply sup_le hle
      intro a b hab
      rcases (edge_adj ..).mp hab with ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), _⟩
      · exact hw
      · exact hw.symm
    have hc := hm _ hk (leaf_free hf h)
    rw [edgeCount, edgeCount, H.card_edgeFinset_sup_edge hn hw.ne] at hc
    omega
  rw [edgeCount, ← H.sum_degrees_eq_twice_card_edges]
  calc G.support.ncard ≤ H.support.ncard := Set.ncard_le_ncard hsub
       _ = (Finset.univ.filter (fun v => v ∈ H.support)).card := by
          rw [Set.ncard_eq_toFinset_card]
          congr 1
          ext x
          simp
       _ ≤ ∑ v, H.degree v := by
          rw [Finset.card_filter]
          apply Finset.sum_le_sum
          intro v _
          split_ifs with h
          · exact (H.degree_pos_iff_mem_support v).mpr h
          · exact Nat.zero_le _
private theorem color_bound {V : Type} [Fintype V] (G H : SimpleGraph V)
    (hm : ∀ K ≤ G, (cycleGraph 4).Free K → K.edgeSet.ncard ≤ H.edgeSet.ncard)
    (p : ℕ) [Fact p.Prime] (hn : G.support.ncard ≤ p * p) :
    G.edgeSet.ncard ≤ p * H.edgeSet.ncard := by
  classical
  obtain ⟨emb⟩ : Nonempty (G.support ↪ ZMod p × ZMod p) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Set.ncard_eq_toFinset_card] at hn
    simpa [Fintype.card_prod, ZMod.card] using hn
  let lab (v : V) : ZMod p × ZMod p := if h : v ∈ G.support then emb ⟨v,h⟩ else 0
  have inj {v w : V} (hv : v ∈ G.support) (hw : w ∈ G.support) (e : lab v = lab w) : v = w := by
    have e' : emb ⟨v,hv⟩ = emb ⟨w,hw⟩ := by simpa [lab, hv, hw] using e
    exact congrArg Subtype.val (emb.injective e')
  let c : Sym2 V → ZMod p := Sym2.lift ⟨fun v w => (lab v).1 * (lab w).1 + (lab v).2 + (lab w).2,
    fun _ _ => by ring⟩
  let K (t : ZMod p) : SimpleGraph V := {
    Adj := fun v w => G.Adj v w ∧ c s(v,w) = t
    symm := ⟨fun v w h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun v h => h.1.ne rfl⟩ }
  have hK (t : ZMod p) : K t ≤ G := fun _ _ e => e.1
  have free (t : ZMod p) : (cycleGraph 4).Free (K t) := by
    rintro ⟨f⟩
    let X (i : Fin 4) := (lab (f.toHom i)).1
    let Y (i : Fin 4) := (lab (f.toHom i)).2
    have e (i j : Fin 4) (a : (cycleGraph 4).Adj i j) :
        X i * X j + Y i + Y j = t := (f.toHom.map_adj a).2
    have hs (i : Fin 4) : f.toHom i ∈ G.support := by
      have a : (cycleGraph 4).Adj i (i+1) := by fin_cases i <;> decide
      exact ((hK t) (f.toHom.map_adj a)).mem_support_left
    have neq (i j : Fin 4) (h : i ≠ j) (x : X i = X j) (y : Y i = Y j) : False :=
      h (f.injective (inj (hs i) (hs j) (Prod.ext x y)))
    have A := e 0 1 (by decide)
    have B := e 2 1 (by decide)
    have C := e 2 3 (by decide)
    have D := e 0 3 (by decide)
    have hz : (X 0 - X 2) * (X 1 - X 3) = 0 := by linear_combination A - B + C - D
    rcases mul_eq_zero.mp hz with h | h
    · have x := sub_eq_zero.mp h
      rw [x] at A
      exact neq 0 2 (by decide) x (by linear_combination A - B)
    · have x := sub_eq_zero.mp h
      rw [x] at A
      exact neq 1 3 (by decide) x (by linear_combination A - D)
  have fib (t : ZMod p) : G.edgeFinset.filter (fun a => c a = t) = (K t).edgeFinset := by
    ext a
    induction a using Sym2.inductionOn with
    | _ v w => simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]; rfl
  have total := Finset.card_eq_sum_card_fiberwise (s := G.edgeFinset) (t := Finset.univ)
    (f := c) (by intro a ha; simp)
  rw [edgeCount, total]
  calc (∑ t : ZMod p, (G.edgeFinset.filter (fun a => c a = t)).card)
        ≤ ∑ _ : ZMod p, H.edgeSet.ncard := by
          apply Finset.sum_le_sum
          intro t _
          rw [fib, ← edgeCount]
          exact hm _ (hK t) (free t)
       _ = _ := by simp [ZMod.card]
theorem result : type_of% @Erdos1008.erdos_1008 := by
  classical
  refine ⟨1/2, by norm_num, ?_⟩
  intro V _ G
  have fb : (cycleGraph 4).Free (⊥ : SimpleGraph V) := by
    apply free_bot
    intro h
    have a : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at a
    exact a
  by_cases hs : G.support.Nonempty
  · let S := Finset.univ.filter (fun H : SimpleGraph V => H ≤ G ∧ (cycleGraph 4).Free H)
    have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, fb⟩⟩
    obtain ⟨H, hH, hmax⟩ := S.exists_max_image (fun H => H.edgeSet.ncard) hS
    obtain ⟨hle, hf⟩ := (Finset.mem_filter.mp hH).2
    have hm (K : SimpleGraph V) (hk : K ≤ G) (hfree : (cycleGraph 4).Free K) :
        K.edgeSet.ncard ≤ H.edgeSet.ncard :=
      hmax K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hfree⟩)
    refine ⟨H, hle, hf, ?_⟩
    let n := G.support.ncard
    let m := G.edgeSet.ncard
    let k := H.edgeSet.ncard
    have hn : 0 < n := (Set.ncard_pos (Set.toFinite _)).mpr hs
    obtain ⟨p, hp, hlow, hhigh⟩ := Nat.bertrand n.sqrt (Nat.sqrt_pos.mpr hn).ne'
    letI : Fact p.Prime := ⟨hp⟩
    have hsparse : n ≤ 2*k := support_bound G H hle hf hm
    have hdense : m ≤ p*k := color_bound G H hm p (Nat.sqrt_lt.mp hlow).le
    have hp2 : p^2 ≤ 4*n := calc
      p^2 ≤ (2*n.sqrt)^2 := Nat.pow_le_pow_left hhigh _
      _ ≤ 4*n := by nlinarith only [Nat.sqrt_le' n]
    have hc : m^2 ≤ (2*k)^3 := calc
      m^2 ≤ (p*k)^2 := Nat.pow_le_pow_left hdense _
      _ = p^2 * k^2 := mul_pow .. 
      _ ≤ (4*n)*k^2 := Nat.mul_le_mul_right _ hp2
      _ ≤ (4*(2*k))*k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsparse)
      _ = (2*k)^3 := by ring
    have hr : (m : ℝ)^2 ≤ (2*(k : ℝ))^3 := by exact_mod_cast hc
    have hpow : ((m : ℝ)^(2/3 : ℝ))^3 ≤ (2*(k : ℝ))^3 := by
      calc ((m : ℝ)^(2/3 : ℝ))^3 = (m : ℝ)^((2/3 : ℝ)*(3 : ℝ)) := by
             rw [Real.rpow_mul (by positivity)]; norm_num
           _ = (m : ℝ)^2 := by norm_num
           _ ≤ _ := hr
    have h := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow
    change 1/2 * (m : ℝ)^(2/3 : ℝ) ≤ (k : ℝ)
    linarith
  · have h : G = ⊥ := le_bot_iff.mp (fun _ _ ha => False.elim (hs ⟨_, ha.mem_support_left⟩))
    subst G
    refine ⟨⊥, le_rfl, fb, ?_⟩
    simp [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

end Submission
