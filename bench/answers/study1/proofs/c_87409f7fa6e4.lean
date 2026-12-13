import FormalConjectures.ErdosProblems.«1098»
/-! # Bounds on noncommuting sets -/
namespace Birch
open Erdos1098
variable {G : Type*} [Group G]
private theorem maximal_extendable
    (H : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (P : Finset G → Prop) (h₀ : P ∅)
    (hP : ∀ s, P s → (nonCommutingGraph G).IsClique (s : Set G)) :
    ∃ s, P s ∧ ∀ t, P t → ¬ s < t := by
  classical
  by_contra! hn
  let D := {s : Finset G // P s}
  have grow (s : D) : ∃ t : D, s.val < t.val := by
    obtain ⟨t, ht, hst⟩ := hn s.val s.property
    exact ⟨⟨t, ht⟩, hst⟩
  choose f hf using grow
  let u : ℕ → D := Nat.rec ⟨∅, h₀⟩ (fun _ s => f s)
  have hm : StrictMono (fun n => (u n).val) :=
    strictMono_nat_of_lt_succ (fun n => hf (u n))
  let U : Set G := ⋃ n, ((u n).val : Set G)
  have inc (n : ℕ) : ((u n).val : Set G) ⊆ U :=
    Set.subset_iUnion (fun j : ℕ => ((u j).val : Set G)) n
  have hU : (nonCommutingGraph G).IsClique U := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact hP _ (u (max i j)).property (hm.monotone (le_max_left i j) hi)
      (hm.monotone (le_max_right i j) hj) hxy
  let T := (H U hU).toFinset
  have bound (n : ℕ) : (u n).val.card ≤ T.card := by
    apply Finset.card_le_card
    intro x hx
    exact (H U hU).mem_toFinset.mpr (inc n hx)
  have hc : StrictMono (fun n => (u n).val.card) :=
    fun _ _ h => Finset.card_lt_card (hm h)
  have h := hc.id_le (T.card + 1)
  exact (Nat.not_succ_le_self T.card) (h.trans (bound (T.card + 1)))
theorem exists_abelian_centralizer
    (H : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ t : Finset G, ∀ a b : G, (∀ x ∈ t, Commute x a) →
      (∀ x ∈ t, Commute x b) → Commute a b := by
  classical
  let P (s : Finset G) := (nonCommutingGraph G).IsClique (s : Set G) ∧
    ∃ r : G, ∀ x ∈ s, ¬ Commute x r
  have h₀ : P ∅ := ⟨by simp, 1, by simp⟩
  obtain ⟨s, ⟨hs, r, hr⟩, hm⟩ := maximal_extendable H P h₀ (fun _ h => h.1)
  refine ⟨insert r s, ?_⟩
  intro a b ha hb
  by_contra hab
  have old (c : G) (hc : ∀ x ∈ insert r s, Commute x c) :
      ∀ x ∈ s, ¬ Commute x (r*c) := by
    intro x hx h
    apply hr x hx
    apply mul_right_cancel (b := c)
    calc
      x * r * c = x * (r*c) := mul_assoc _ _ _
      _ = (r*c)*x := h.eq
      _ = r*x*c := by rw [mul_assoc r c x, (hc x (Finset.mem_insert_of_mem hx)).symm.eq, mul_assoc]
  have newpair : ¬ Commute (r*a) (r*b) := by
    intro h
    apply hab
    have h₁ : r*a*(r*b) = r*r*(a*b) := by
      rw [mul_assoc r a, ← mul_assoc a r, (ha r (Finset.mem_insert_self _ _)).symm.eq,
        mul_assoc r a, mul_assoc]
    have h₂ : r*b*(r*a) = r*r*(b*a) := by
      rw [mul_assoc r b, ← mul_assoc b r, (hb r (Finset.mem_insert_self _ _)).symm.eq,
        mul_assoc r b, mul_assoc]
    exact mul_left_cancel (h₁.symm.trans (h.eq.trans h₂))
  have hnew : r*a ∉ s := fun h => old a ha _ h (Commute.refl _)
  apply hm (insert (r*a) s) _ (Finset.ssubset_insert hnew)
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun h => old a ha _ hy (Eq.symm h)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact old a ha _ hx
      · exact hs hx hy hxy
  · refine ⟨r*b, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact newpair
    · exact old b hb _ hx

theorem coset_comm {G : Type*} [Group G] (g a b : G) (hab : a*b=b*a) :
    (g*a)*(g*b) = (g*b)*(g*a) ↔ a*g*a⁻¹=b*g*b⁻¹ := by
  have h₁ : (g*a)*(g*b)=g*((a*g*a⁻¹)*(a*b)) := by group
  have h₂ : (g*b)*(g*a)=g*((b*g*b⁻¹)*(a*b)) := by rw [hab]; group
  rw [h₁,h₂]
  constructor
  · intro h
    exact mul_right_cancel (mul_left_cancel h)
  · intro h
    rw [h]

private def conjugates {G : Type*} [Group G] (g : G) : Set G :=
  Set.range (fun a : G => a*g*a⁻¹)

private def sig {G I : Type*} [Group G] (v : I → G) (a : G) (i : I) : conjugates (v i) :=
  ⟨a*v i*a⁻¹, a, rfl⟩

private theorem sig_comm {I : Type*} (v : I → G) {a b : G}
    (h : sig v a = sig v b) (i : I) : Commute (v i) (a⁻¹*b) := by
  have e : a*v i*a⁻¹ = b*v i*b⁻¹ := congrArg Subtype.val (congrFun h i)
  show v i * (a⁻¹*b) = (a⁻¹*b)*v i
  calc
    _ = a⁻¹*(a*v i*a⁻¹)*b := by group
    _ = a⁻¹*(b*v i*b⁻¹)*b := by rw [e]
    _ = _ := by group

theorem bounded_of_fc (hfc : ∀ g : G, (conjugates g).Finite)
    (t : Finset G) (ht : ∀ a b : G, (∀ x ∈ t, Commute x a) →
      (∀ x ∈ t, Commute x b) → Commute a b) :
    ∃ n : ℕ, ∀ s : Finset G, (nonCommutingGraph G).IsClique (s : Set G) → s.card ≤ n := by
  classical
  letI (g : G) : Fintype (conjugates g) := (hfc g).fintype
  let v : t → G := Subtype.val
  let R := Set.range (sig v)
  let rep (k : R) : G := Classical.choose k.property
  have hrep (k : R) : sig v (rep k) = k.val := Classical.choose_spec k.property
  let color (x : G) := (sig v x, sig rep x)
  refine ⟨Fintype.card ((∀ i, conjugates (v i)) × (∀ k, conjugates (rep k))), ?_⟩
  intro s hs
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn color (fun _ _ => Finset.mem_univ _)
  intro x hx y hy he
  by_contra hne
  apply hs hx hy hne
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  let k : R := ⟨sig v x, x, rfl⟩
  let r := rep k
  have ha : ∀ w ∈ t, Commute w (r⁻¹*x) := fun w hw => sig_comm v (hrep k) ⟨w, hw⟩
  have hb : ∀ w ∈ t, Commute w (x⁻¹*y) := fun w hw => sig_comm v e₁ ⟨w, hw⟩
  have hr : Commute r (x⁻¹*y) := sig_comm rep e₂ k
  have h := hr.mul_left (ht _ _ ha hb)
  have hx' : r*(r⁻¹*x) = x := by group
  rw [hx'] at h
  calc
    x*y = x*(x*(x⁻¹*y)) := by group
    _ = x*((x⁻¹*y)*x) := congrArg (x * ·) h.eq
    _ = y*x := by group
theorem finite_classes
    (H : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (g : G) : (conjugates g).Finite := by
  classical
  let f (a : G) := a*g*a⁻¹
  let N (s : Finset G) : Set G := {a | ∀ x ∈ s, ¬ Commute x a}
  let P (s : Finset G) := (nonCommutingGraph G).IsClique (s : Set G) ∧ (f '' N s).Infinite
  by_contra h
  have h₀ : P ∅ := by
    refine ⟨by simp, ?_⟩
    simpa [N, f, conjugates] using h
  obtain ⟨s, ⟨hs, hInf⟩, hmax⟩ := maximal_extendable H P h₀ (fun _ hp => hp.1)
  have few (a : G) (ha : a ∈ N s) : (f '' N (insert a s)).Finite := by
    by_contra hbad
    have hnot : a ∉ s := fun has => ha a has (Commute.refl a)
    apply hmax (insert a s) _ (Finset.ssubset_insert hnot)
    refine ⟨?_, hbad⟩
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxa | hxs
    · rcases Finset.mem_insert.mp hy with hya | hys
      · exact (hxy (hxa.trans hya.symm)).elim
      · rw [hxa]
        exact fun e => ha y hys e.symm
    · rcases Finset.mem_insert.mp hy with hya | hys
      · rw [hya]
        exact ha x hxs
      · exact hs hxs hys hxy
  let Q (t : Finset G) := (nonCommutingGraph G).IsClique (t : Set G) ∧
    ∀ y ∈ t, g⁻¹*y ∈ N s
  have q₀ : Q ∅ := ⟨by simp, by simp⟩
  obtain ⟨t, ⟨ht, hN⟩, htmax⟩ := maximal_extendable H Q q₀ (fun _ hp => hp.1)
  let bad (y : G) := insert (f (g⁻¹*y)) (f '' N (insert (g⁻¹*y) s))
  have hfin : (⋃ y ∈ (t : Set G), bad y).Finite :=
    t.finite_toSet.biUnion (fun y hy => (few _ (hN y hy)).insert _)
  obtain ⟨c, hc, hc'⟩ := Set.not_subset.mp (fun hh => hInf (hfin.subset hh))
  obtain ⟨a, ha, rfl⟩ := hc
  have extend (y : G) (hy : y ∈ t) : ¬ Commute y (g*a) := by
    have avoid : f a ∉ bad y := fun hmem => hc' (Set.mem_iUnion.mpr
      ⟨y, Set.mem_iUnion.mpr ⟨hy, hmem⟩⟩)
    have hab : Commute (g⁻¹*y) a := by
      by_contra hn
      apply avoid
      apply Set.mem_insert_of_mem
      refine ⟨a, ?_, rfl⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hn
      · exact ha x hx
    have hne : f a ≠ f (g⁻¹*y) := fun he => avoid (Set.mem_insert_iff.mpr (Or.inl he))
    intro he
    apply hne
    apply Eq.symm
    apply (coset_comm g (g⁻¹*y) a hab.eq).mp
    simpa [mul_assoc] using he.eq
  have hn : g*a ∉ t := fun hh => extend _ hh (Commute.refl _)
  apply htmax (insert (g*a) t) _ (Finset.ssubset_insert hn)
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact fun e => extend y hy e.symm
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact extend x hx
      · exact ht hx hy hxy
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using ha
    · exact hN y hy
end Birch

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  intro G _ H
  obtain ⟨t, ht⟩ := Birch.exists_abelian_centralizer H
  exact Birch.bounded_of_fc (Birch.finite_classes H) t ht
