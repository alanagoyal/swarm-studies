import FormalConjectures.ErdosProblems.«1008»

/-! A finite-field construction for Erdős Problem 1008. -/

open scoped Sym2
open SimpleGraph Finset
namespace Maple
variable {V K : Type*} [Field K]

def UniqueAt (G : SimpleGraph V) (x y : V → K) (a b : V) : Prop :=
  ∀ w, G.Adj a w → x w = x b → y w = y b → w = b

def good (G : SimpleGraph V) (x y : V → K) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ UniqueAt G x y a b ∧ UniqueAt G x y b a
  symm := by constructor; intro a b h; exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

def bucket (G : SimpleGraph V) (x y : V → K) (t : K) : SimpleGraph V where
  Adj a b := (good G x y).Adj a b ∧ y a + y b - x a * x b = t
  symm := by constructor; intro a b h; exact ⟨h.1.symm, by rw [add_comm, mul_comm]; exact h.2⟩
  loopless := by constructor; intro a h; exact (show (good G x y).Adj a a from h.1).ne rfl

theorem bucket_le (G : SimpleGraph V) (x y : V → K) (t : K) : bucket G x y t ≤ G :=
  fun _ _ h => h.1.1

theorem bucket_free (G : SimpleGraph V) (x y : V → K) (t : K) :
    (cycleGraph 4).Free (bucket G x y t) := by
  rintro ⟨f⟩
  have e01 := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have e12 := f.toHom.map_adj (show (cycleGraph 4).Adj 1 2 by decide)
  have e23 := f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  have e30 := f.toHom.map_adj (show (cycleGraph 4).Adj 3 0 by decide)
  have hp : (x (f.toHom 0) - x (f.toHom 2)) * (x (f.toHom 1) - x (f.toHom 3)) = 0 := by
    linear_combination -e01.2 + e12.2 - e23.2 + e30.2
  rcases mul_eq_zero.mp hp with ha | hb
  · have hx := sub_eq_zero.mp ha
    have hy : y (f.toHom 0) = y (f.toHom 2) := by
      have H := e01.2
      rw [hx] at H
      linear_combination H - e12.2
    have he := e12.1.2.1 (f.toHom 0) e01.1.1.symm hx hy
    exact (by decide : (0 : Fin 4) ≠ 2) (f.injective' he)
  · have hx := sub_eq_zero.mp hb
    have hy : y (f.toHom 1) = y (f.toHom 3) := by
      have H := e12.2
      rw [hx] at H
      linear_combination H - e23.2
    have he := e23.1.2.1 (f.toHom 1) e12.1.1.symm hx hy
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective' he)

theorem edge_count {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  have h : (↑G.edgeFinset : Set (Sym2 V)) = G.edgeSet := by ext; simp
  exact (congrArg Set.ncard h).symm.trans (Set.ncard_coe_finset _)

theorem exists_bucket [Fintype V] [Fintype K] (G : SimpleGraph V) (x y : V → K) :
    ∃ t : K, (good G x y).edgeSet.ncard ≤ Fintype.card K * (bucket G x y t).edgeSet.ncard := by
  classical
  let B := fun t => (bucket G x y t).edgeFinset
  have cover : (good G x y).edgeFinset ⊆ univ.biUnion B := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      apply mem_biUnion.mpr
      refine ⟨y a + y b - x a * x b, mem_univ _, ?_⟩
      exact SimpleGraph.mem_edgeFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp he, rfl⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (univ : Finset K) (fun t => (B t).card) univ_nonempty
  refine ⟨t, ?_⟩
  calc
    _ = (good G x y).edgeFinset.card := edge_count _
    _ ≤ (univ.biUnion B).card := card_le_card cover
    _ ≤ ∑ s : K, (B s).card := card_biUnion_le
    _ ≤ ∑ _s : K, (B t).card := sum_le_sum fun s hs => hmax s hs
    _ = _ := by simp only [sum_const, card_univ, smul_eq_mul, edge_count, B]

theorem collision_count {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (w b : V) (h : w ≠ b) :
    (univ.filter fun L : V → C => L w = L b).card * Fintype.card C ≤ Fintype.card (V → C) := by
  classical
  let S := univ.filter fun L : V → C => L w = L b
  let f : S × C → (V → C) := fun p => Function.update p.1.val w p.2
  have inj : Function.Injective f := by
    rintro ⟨⟨L,hL⟩,k⟩ ⟨⟨M,hM⟩,j⟩ he
    change Function.update L w k = Function.update M w j at he
    have hL' : L w = L b := (mem_filter.mp hL).2
    have hM' : M w = M b := (mem_filter.mp hM).2
    have hn (v : V) (hv : v ≠ w) : L v = M v := by
      simpa [Function.update_of_ne hv] using congrFun he v
    have hLM : L = M := by
      funext v
      by_cases hv : v = w
      · subst v
        exact hL'.trans ((hn b h.symm).trans hM'.symm)
      · exact hn v hv
    have hkj : k = j := by simpa using congrFun he w
    subst M
    subst j
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f inj

noncomputable def nonunique {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V) (a b : V) :
    Finset (V → C) := by
  classical
  exact univ.filter fun L => ∃ w, G.Adj a w ∧ w ≠ b ∧ L w = L b

@[simp] theorem mem_nonunique {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V)
    (a b : V) (L : V → C) : L ∈ nonunique G a b ↔ ∃ w, G.Adj a w ∧ w ≠ b ∧ L w = L b := by
  classical
  simp [nonunique]

theorem nonunique_count {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) :
    (nonunique (C := C) G a b).card * Fintype.card C ≤ G.degree a * Fintype.card (V → C) := by
  classical
  let S := (G.neighborFinset a).erase b
  let B := fun w => univ.filter fun L : V → C => L w = L b
  have hsub : nonunique G a b ⊆ S.biUnion B := by
    intro L hL
    obtain ⟨w,hw,hne,he⟩ := (mem_nonunique G a b L).mp hL
    exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hne,(G.mem_neighborFinset a w).mpr hw⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩
  calc
    _ ≤ (∑ w ∈ S, (B w).card) * Fintype.card C :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ w ∈ S, (B w).card * Fintype.card C := sum_mul ..
    _ ≤ ∑ _w ∈ S, Fintype.card (V → C) := by
      apply sum_le_sum
      intro w hw
      exact collision_count w b (mem_erase.mp hw).1
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (card_le_card (erase_subset b _)).trans_eq (G.card_neighborFinset_eq_degree a)

noncomputable def labelsFor [Fintype V] [DecidableEq V] [Fintype K] (G : SimpleGraph V) (e : Sym2 V) :
    Finset (V → K × K) := by
  classical
  exact univ.filter fun L => e ∈ (good G (fun v => (L v).1) (fun v => (L v).2)).edgeSet

theorem mem_labelsFor [Fintype V] [DecidableEq V] [Fintype K] (G : SimpleGraph V) (e : Sym2 V) (L : V → K × K) :
    L ∈ labelsFor G e ↔ e ∈ (good G (fun v => (L v).1) (fun v => (L v).2)).edgeSet := by
  classical
  simp [labelsFor]

theorem many_labels [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (degreeBound : ∀ v, 4 * G.degree v ≤ Fintype.card (K × K))
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Fintype.card (V → K × K) ≤ 2 * (labelsFor (K := K) G e).card := by
  classical
  induction e using Sym2.inductionOn with
  | _ a b =>
    let A := nonunique (C := K × K) G a b
    let B := nonunique (C := K × K) G b a
    let T := labelsFor (K := K) G s(a,b)
    have cover : (univ : Finset (V → K × K)) ⊆ T ∪ (A ∪ B) := by
      intro L _
      by_cases hA : L ∈ A
      · exact mem_union_right _ (mem_union_left _ hA)
      by_cases hB : L ∈ B
      · exact mem_union_right _ (mem_union_right _ hB)
      apply mem_union_left
      apply (mem_labelsFor G _ L).mpr
      refine ⟨he, ?_, ?_⟩
      · intro w hw hx hy
        by_contra hn
        exact hA ((mem_nonunique G a b L).mpr ⟨w,hw,hn,Prod.ext hx hy⟩)
      · intro w hw hx hy
        by_contra hn
        exact hB ((mem_nonunique G b a L).mpr ⟨w,hw,hn,Prod.ext hx hy⟩)
    have hu := (card_le_card cover).trans (card_union_le ..)
    have huv := card_union_le A B
    have hA := nonunique_count (C := K × K) G a b
    have hB := nonunique_count (C := K × K) G b a
    change A.card * _ ≤ _ at hA
    change B.card * _ ≤ _ at hB
    rw [card_univ] at hu
    have hdeg : 2 * (G.degree a + G.degree b) ≤ Fintype.card (K × K) := by
      have := degreeBound a
      have := degreeBound b
      omega
    have bad : (2 * (A.card + B.card)) * Fintype.card (K × K) ≤
        Fintype.card (V → K × K) * Fintype.card (K × K) := by
      calc
        _ = 2 * (A.card * Fintype.card (K × K) + B.card * Fintype.card (K × K)) := by ring
        _ ≤ 2 * (G.degree a * Fintype.card (V → K × K) + G.degree b * Fintype.card (V → K × K)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hA hB)
        _ = (2 * (G.degree a + G.degree b)) * Fintype.card (V → K × K) := by ring
        _ ≤ Fintype.card (K × K) * Fintype.card (V → K × K) := Nat.mul_le_mul_right _ hdeg
        _ = _ := Nat.mul_comm ..
    have hb := Nat.le_of_mul_le_mul_right bad (Fintype.card_pos (α := K × K))
    change _ ≤ 2 * T.card
    omega

theorem many_good [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hD : ∀ v, 4 * G.degree v ≤ Fintype.card (K × K)) :
    ∃ L : V → K × K, G.edgeSet.ncard ≤
      2 * (good G (fun v => (L v).1) (fun v => (L v).2)).edgeSet.ncard := by
  classical
  let S := G.edgeFinset
  let T := fun L : V → K × K => (good G (fun v => (L v).1) (fun v => (L v).2)).edgeFinset
  have heq (L : V → K × K) : (S.filter fun e => L ∈ labelsFor (K := K) G e) = T L := by
    ext e
    simp only [S, T, mem_filter, mem_labelsFor, SimpleGraph.mem_edgeFinset]
    exact ⟨And.right, fun h => ⟨SimpleGraph.edgeSet_mono (show good G (fun v => (L v).1) (fun v => (L v).2) ≤ G from fun _ _ ha => ha.1) h, h⟩⟩
  have swap : ∑ e ∈ S, (labelsFor (K := K) G e).card = ∑ L, (T L).card := by
    classical
    calc
      _ = ∑ e ∈ S, ∑ L : V → K × K, (if L ∈ labelsFor (K := K) G e then 1 else 0 : ℕ) := by simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro L _
        rw [← heq L]
        simp
  obtain ⟨L, _, hmax⟩ := exists_max_image (univ : Finset (V → K × K)) (fun L => (T L).card) univ_nonempty
  have h : Fintype.card (V → K × K) * S.card ≤ Fintype.card (V → K × K) * (2 * (T L).card) := by
    calc
      _ = ∑ _e ∈ S, Fintype.card (V → K × K) := by simp [mul_comm]
      _ ≤ ∑ e ∈ S, 2 * (labelsFor (K := K) G e).card :=
        sum_le_sum fun e he => many_labels G hD (SimpleGraph.mem_edgeFinset.mp he)
      _ = 2 * ∑ l, (T l).card := by rw [← mul_sum, swap]
      _ ≤ 2 * ∑ _l : V → K × K, (T L).card := Nat.mul_le_mul_left _ (sum_le_sum fun l hl => hmax l hl)
      _ = _ := by simp; ring
  refine ⟨L, ?_⟩
  have hh := Nat.le_of_mul_le_mul_left h (Fintype.card_pos (α := V → K × K))
  simpa only [edge_count, S, T] using hh

def spoke {V : Type*} (G : SimpleGraph V) (p : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a = p ∨ b = p)
  symm := by constructor; intro a b h; exact ⟨h.1.symm,h.2.symm⟩
  loopless := by constructor; intro a h; exact h.1.ne rfl

theorem spoke_free {V : Type*} (G : SimpleGraph V) (p : V) :
    (cycleGraph 4).Free (spoke G p) := by
  rintro ⟨f⟩
  have e01 := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have e23 := f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  rcases e01.2 with h0 | h1 <;> rcases e23.2 with h2 | h3
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective' (h0.trans h2.symm))
  · exact (by decide : (0 : Fin 4) ≠ 3) (f.injective' (h0.trans h3.symm))
  · exact (by decide : (1 : Fin 4) ≠ 2) (f.injective' (h1.trans h2.symm))
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective' (h1.trans h3.symm))

theorem degree_le_spoke {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) :
    G.degree p ≤ (spoke G p).edgeSet.ncard := by
  classical
  let f : G.neighborSet p → (spoke G p).edgeSet := fun v => ⟨s(p,v.1),v.2, Or.inl rfl⟩
  have inj : Function.Injective f := by
    intro a b hab
    have he : s(p,a.1) = s(p,b.1) := congrArg Subtype.val hab
    apply Subtype.ext
    simp at he
    rcases he with he | ⟨h1,h2⟩
    · exact he
    · exact h2.trans h1
  have h := Fintype.card_le_of_injective f inj
  rw [← G.card_neighborSet_eq_degree, edge_count, SimpleGraph.edgeFinset_card]
  exact h

end Maple

theorem Submission.result : type_of% @Erdos1008.erdos_1008 := by
  classical
  refine ⟨1/16, by norm_num, ?_⟩
  intro V _ G
  let m : ℝ := G.edgeSet.ncard
  have hm : 0 ≤ m := Nat.cast_nonneg _
  by_cases hz : G.edgeSet.ncard = 0
  · refine ⟨⊥,bot_le,?_,?_⟩
    · rintro ⟨f⟩
      exact f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
    · simp [hz, Real.zero_rpow (by norm_num : (2/3 : ℝ) ≠ 0)]
  have hm1 : 1 ≤ m := by
    change (1 : ℝ) ≤ (G.edgeSet.ncard : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  let r := m ^ (1/3 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hm1 (by norm_num)
  have hc : r ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  have hs : m ^ (2/3 : ℝ) = r ^ 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  let n := ⌈r⌉₊
  have hn : r ≤ (n : ℝ) := Nat.le_ceil _
  have hn' : (n : ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
  have hnpos : 0 < 2*n := by
    have : (0:ℝ) < n := by linarith
    exact Nat.mul_pos (by decide) (by exact_mod_cast this)
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) hnpos.ne'
  letI : Fact q.Prime := ⟨hq⟩
  have hqlo : 2*r ≤ (q:ℝ) := by
    have : (2:ℝ)*n < q := by exact_mod_cast hlo
    linarith
  have hqhi : (q:ℝ) ≤ 8*r := by
    have : (q:ℝ) ≤ 2*(2*n) := by exact_mod_cast hhi
    linarith
  by_cases hD : ∀ v, 4 * G.degree v ≤ Fintype.card (ZMod q × ZMod q)
  · obtain ⟨L,hL⟩ := Maple.many_good (K := ZMod q) G hD
    obtain ⟨t,ht⟩ := Maple.exists_bucket G (fun v => (L v).1) (fun v => (L v).2)
    let H := Maple.bucket G (fun v => (L v).1) (fun v => (L v).2) t
    refine ⟨H,Maple.bucket_le G _ _ t,Maple.bucket_free G _ _ t,?_⟩
    have hcount : G.edgeSet.ncard ≤ 2 * (q * H.edgeSet.ncard) := by
      rw [ZMod.card] at ht
      exact hL.trans (Nat.mul_le_mul_left _ ht)
    have hreal : m ≤ 2 * ((q:ℝ) * H.edgeSet.ncard) := by dsimp [m]; exact_mod_cast hcount
    have hscale := mul_le_mul_of_nonneg_right hqhi (Nat.cast_nonneg H.edgeSet.ncard : (0:ℝ) ≤ _)
    change (1/16:ℝ) * m ^ (2/3:ℝ) ≤ _
    rw [hs]
    by_contra! hbad
    have := mul_lt_mul_of_pos_right hbad (show 0 < r by linarith)
    nlinarith
  · push Not at hD
    obtain ⟨p,hp⟩ := hD
    refine ⟨Maple.spoke G p,fun _ _ h => h.1,Maple.spoke_free G p,?_⟩
    simp only [Fintype.card_prod, ZMod.card] at hp
    have hdeg : (q:ℝ)*q < 4 * G.degree p := by exact_mod_cast hp
    have hcount : (G.degree p : ℝ) ≤ (Maple.spoke G p).edgeSet.ncard := by
      exact_mod_cast Maple.degree_le_spoke G p
    change (1/16:ℝ) * m ^ (2/3:ℝ) ≤ _
    rw [hs]
    have hsq := mul_self_le_mul_self (show (0:ℝ) ≤ 2*r by linarith) hqlo
    nlinarith
