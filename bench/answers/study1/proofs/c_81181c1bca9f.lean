import FormalConjectures.ErdosProblems.«639»

namespace Birch
open Finset

variable {n : ℕ}
abbrev Free (C : Sym2 (Fin n) → Fin 2) (a b : Fin n) :=
  s(a,b) ∈ Erdos639.uncoveredEdges C

private theorem flip {C : Sym2 (Fin n) → Fin 2} {a b : Fin n} (h : Free C a b) :
    Free C b a := by rwa [Free, Sym2.eq_swap]

private theorem ne_of_free {C : Sym2 (Fin n) → Fin 2} {a b : Fin n} (h : Free C a b) :
    a ≠ b := by
  rintro rfl
  exact h.1 (by simp)

open Classical in
noncomputable def N (C : Sym2 (Fin n) → Fin 2) (U : Finset (Fin n)) (a : Fin n) :=
  U.filter (fun b => Free C a b)

open Classical in
noncomputable def E (C : Sym2 (Fin n) → Fin 2) (U : Finset (Fin n)) :=
  U.sym2.filter (fun e => e ∈ Erdos639.uncoveredEdges C)

@[simp] private theorem memN {C : Sym2 (Fin n) → Fin 2} {a b : Fin n} {U : Finset (Fin n)} :
    b ∈ N C U a ↔ b ∈ U ∧ Free C a b := by classical simp [N]

@[simp] private theorem memE {C : Sym2 (Fin n) → Fin 2} {a b : Fin n} {U : Finset (Fin n)} :
    s(a,b) ∈ E C U ↔ (a ∈ U ∧ b ∈ U) ∧ Free C a b := by classical simp [E, Free]

theorem split_bound (C : Sym2 (Fin n) → Fin 2) (U V : Finset (Fin n)) (d : ℕ)
    (hdeg : ∀ v ∈ U \ V, (N C U v).card ≤ d) :
    (E C U).card ≤ (E C V).card + (U \ V).card * d := by
  classical
  let I (v : Fin n) := (N C U v).image (fun w => s(v,w))
  have sub : E C U ⊆ E C V ∪ ((U \ V).biUnion I) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      obtain ⟨⟨ha,hb⟩,hf⟩ := memE.mp h
      by_cases h₁ : a ∈ V
      · by_cases h₂ : b ∈ V
        · exact mem_union_left _ (memE.mpr ⟨⟨h₁,h₂⟩,hf⟩)
        · apply mem_union_right
          apply mem_biUnion.mpr
          exact ⟨b,mem_sdiff.mpr ⟨hb,h₂⟩,mem_image.mpr ⟨a,memN.mpr ⟨ha,flip hf⟩,Sym2.eq_swap⟩⟩
      · apply mem_union_right
        exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,h₁⟩,mem_image.mpr ⟨b,memN.mpr ⟨hb,hf⟩,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ (E C V).card + ∑ v ∈ U \ V, (I v).card := by
      gcongr
      exact card_biUnion_le
    _ ≤ (E C V).card + ∑ _v ∈ U \ V, d := by
      gcongr with v hv
      exact (card_image_le).trans (hdeg v hv)
    _ = _ := by simp

private theorem noMono {n : ℕ} {C : Sym2 (Fin n) → Fin 2} {a b w : Fin n}
    (h : Free C a b) (ha : w ≠ a) (hb : w ≠ b)
    (h₁ : C s(a,w) = C s(a,b)) (h₂ : C s(b,w) = C s(a,b)) : False :=
  h.2 a b rfl ⟨w, ha, hb, h₁, h₂⟩

theorem apex {n : ℕ} {C : Sym2 (Fin n) → Fin 2} {a b c w : Fin n}
    (hab : Free C a b) (hac : Free C a c) (hbc : Free C b c)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (wa : w ≠ a) (wb : w ≠ b) (wc : w ≠ c) :
    C s(a,w) ≠ C s(a,b) := by
  intro eq
  have hb : C s(b,w) ≠ C s(a,b) := fun h => noMono hab wa wb eq h
  have hc : C s(c,w) ≠ C s(a,c) := fun h => noMono hac wa wc (eq.trans same) h
  apply noMono hbc wb wc <;> omega

open Classical in

theorem sparse_of_fork {n : ℕ} (C : Sym2 (Fin n) → Fin 2) (U : Finset (Fin n)) {a b c : Fin n} (haU : a ∈ U)
    (hab : Free C a b) (hac : Free C a c) (hbc : Free C b c)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c)) :
    ∃ v ∈ U, (N C U v).card ≤ 4 := by
  classical
  let T : Finset (Fin n) := {a,b,c}
  have apex' {w : Fin n} (hw : w ∉ T) : C s(a,w) ≠ C s(a,b) := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    apply apex hab hac hbc same diff <;> tauto
  have other {p w : Fin n} (hp : p ∉ T) (hw : w ∉ T) (hwp : w ≠ p)
      (hap : Free C a p) : C s(p,w) = C s(a,b) := by
    have ha : w ≠ a := by
      intro e
      simpa [T,e] using hw
    have h₁ := apex' hp
    have h₂ := apex' hw
    have h₃ : C s(a,w) = C s(a,p) := by omega
    have h₄ : C s(p,w) ≠ C s(a,p) := fun h => noMono hap ha hwp h₃ h
    omega
  have bound {v d : Fin n} (h : ∀ w ∈ U, Free C v w → w ∉ T → w = d) :
      (N C U v).card ≤ 4 := by
    have sub : N C U v ⊆ insert d T := by
      intro w hw
      by_cases ht : w ∈ T
      · exact Finset.mem_insert_of_mem ht
      · exact Finset.mem_insert.mpr (Or.inl (h w (memN.mp hw).1 (memN.mp hw).2 ht))
    calc
      _ ≤ (insert d T).card := Finset.card_le_card sub
      _ ≤ 4 := by
        dsimp [T]
        calc
          _ ≤ ({a,b,c} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({b,c} : Finset (Fin n)).card + 1) + 1 := by
            gcongr
            exact Finset.card_insert_le _ _
          _ ≤ ((({c} : Finset (Fin n)).card + 1) + 1) + 1 := by
            gcongr
            exact Finset.card_insert_le _ _
          _ = 4 := by simp
  by_cases ex : ∃ p ∈ U, Free C a p ∧ p ∉ T
  · obtain ⟨p,hpU,hp,hpt⟩ := ex
    by_cases ex₂ : ∃ q ∈ U, Free C a q ∧ q ∉ T ∧ q ≠ p
    · obtain ⟨q,_,hq,hqt,hqp⟩ := ex₂
      refine ⟨p, hpU, bound (d := q) ?_⟩
      intro w _ hw hwt
      by_contra hwq
      have hwp : w ≠ p := by
        rintro rfl
        exact hw.1 (by simp)
      have eq₁ := other hpt hwt hwp hp
      have eq₂ := other hpt hqt hqp hp
      have eq₃ := other hqt hwt hwq hq
      rw [Sym2.eq_swap] at eq₃
      exact noMono hw hqp (Ne.symm hwq) (eq₂.trans eq₁.symm) (eq₃.trans eq₁.symm)
    · refine ⟨a, haU, bound (d := p) ?_⟩
      intro w hwU hw ht
      by_contra ne
      exact ex₂ ⟨w, hwU, hw, ht, ne⟩
  · exact ⟨a, haU, bound (d := a) (fun w hwU hw ht => (ex ⟨w,hwU,hw,ht⟩).elim)⟩


theorem sparse_triangle (C : Sym2 (Fin n) → Fin 2) (U : Finset (Fin n))
    {a b c : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (ab : Free C a b) (ac : Free C a c) (bc : Free C b c) :
    ∃ v ∈ U, (N C U v).card ≤ 4 := by
  have no : ¬ (C s(a,b) = C s(a,c) ∧ C s(a,b) = C s(b,c)) := by
    rintro ⟨h,k⟩
    exact noMono ab (ne_of_free ac).symm (ne_of_free bc).symm h.symm k.symm
  by_cases e : C s(a,b) = C s(a,c)
  · exact sparse_of_fork C U ha ab ac bc e (fun f => no ⟨e,f⟩)
  by_cases f : C s(a,b) = C s(b,c)
  · apply sparse_of_fork C U hb (flip ab) bc ac
    · rwa [Sym2.eq_swap (a := b) (b := a)]
    · rwa [Sym2.eq_swap (a := b) (b := a)]
  apply sparse_of_fork C U hc (flip ac) (flip bc) ab
  · rw [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := c) (b := b)]
    omega
  · rw [Sym2.eq_swap (a := c) (b := a)]
    exact Ne.symm e

private theorem counted (C : Sym2 (Fin n) → Fin 2) (U : Finset (Fin n)) :
    ∃ k ≤ U.card, 4 * (E C U).card ≤ k * k + 16 * (U.card - k) := by
  classical
  by_cases small : ∃ v ∈ U, (N C U v).card ≤ 4
  · obtain ⟨v,hv,hv4⟩ := small
    have lost := split_bound C U (U.erase v) 4 (by
      intro w hw
      have h := Finset.mem_sdiff.mp hw
      have e : w = v := by
        by_contra ne
        exact h.2 (mem_erase.mpr ⟨ne,h.1⟩)
      simpa [e] using hv4)
    have diff : U \ U.erase v = {v} := by ext w; by_cases e : w = v <;> simp [e,hv]
    rw [diff] at lost
    simp only [card_singleton, one_mul] at lost
    have sub := counted C (U.erase v)
    obtain ⟨k,hk,he⟩ := sub
    have card := card_erase_of_mem hv
    have pos := card_pos.mpr ⟨v,hv⟩
    exact ⟨k,by omega,by omega⟩
  · refine ⟨U.card,le_rfl,?_⟩
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    by_cases ne : U.Nonempty
    · obtain ⟨v,hv,hm⟩ := U.exists_max_image (fun w => (N C U w).card) ne
      let W := N C U v
      have empty : E C W = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e
        induction e using Sym2.inductionOn with
        | _ a b =>
          intro h
          obtain ⟨⟨ha,hb⟩,hab⟩ := memE.mp h
          obtain ⟨haU,hva⟩ := memN.mp ha
          obtain ⟨hbU,hvb⟩ := memN.mp hb
          exact small (sparse_triangle C U hv haU hbU hva hvb hab)
      have sub : W ⊆ U := by intro w hw; exact (memN.mp hw).1
      have lost := split_bound C U W W.card (by
        intro w hw
        exact hm w (mem_sdiff.mp hw).1)
      rw [empty, card_empty, zero_add,card_sdiff_of_subset sub] at lost
      have hw := card_le_card sub
      have hsum : U.card - W.card + W.card = U.card := by omega
      have am (x y : ℕ) : 4*(x*y) ≤ (x+y)*(x+y) := by
        exact_mod_cast (show (4:ℤ)*(x*y) ≤ ((x:ℤ)+y)*((x:ℤ)+y) by
          nlinarith [sq_nonneg ((x:ℤ)-y)])
      calc
        _ ≤ 4 * ((U.card - W.card) * W.card) := Nat.mul_le_mul_left _ lost
        _ ≤ _ := am _ _
        _ = _ := by rw [hsum]
    · have hz := Finset.not_nonempty_iff_eq_empty.mp ne
      subst U
      simp [E]
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hv

end Birch

theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  classical
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn C
  obtain ⟨k,hk,h⟩ := Birch.counted C Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin] at h hk
  have eq : (↑(Birch.E C Finset.univ) : Set (Sym2 (Fin n))) = Erdos639.uncoveredEdges C := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [Birch.E]
  change (Erdos639.uncoveredEdges C).ncard ≤ n ^ 2 / 4
  rw [← eq, Set.ncard_coe_finset]
  have he : 16 * (n-k) ≤ (n+k)*(n-k) := Nat.mul_le_mul_right _ (by omega)
  have hs : n-k+k = n := Nat.sub_add_cancel hk
  have hsq := congrArg (fun j : ℕ => j*j) hs
  have hprod := congrArg (fun j : ℕ => j*(n-k)) hs
  have h' : 4 * (Birch.E C Finset.univ).card ≤ n ^ 2 := by nlinarith
  omega
