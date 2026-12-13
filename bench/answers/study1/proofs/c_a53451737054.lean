import FormalConjectures.ErdosProblems.«1008»
open SimpleGraph Finset
namespace Cedar
open scoped Classical

theorem graph_part {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ Q : Finset (Finset (Sym2 V)), (∀ q ∈ Q, q.card = 4 ∧ q ⊆ G.edgeFinset) ∧
      Q.card ≤ (2 * G.edgeFinset.card) ^ 2 ∧
      ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
        ({s(a,b), s(b,c), s(c,d), s(d,a)} : Finset (Sym2 V)) ∈ Q := by
  classical
  let Tup : Finset (V × V × V × V) := univ.filter (fun t => G.Adj t.1 t.2.1 ∧
    G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2)
  let F : V × V × V × V → Finset (Sym2 V) := fun t =>
    {s(t.1, t.2.1), s(t.2.1, t.2.2.1), s(t.2.2.1, t.2.2.2), s(t.2.2.2, t.1)}
  refine ⟨Tup.image F, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨a, b, c, d⟩, ht, rfl⟩ := Finset.mem_image.mp hq
    simp only [Tup, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hab, hbc, hcd, hda, hac, hbd⟩ := ht
    have h1 := hab.ne; have h2 := hbc.ne; have h3 := hcd.ne; have h4 := hda.ne
    refine ⟨?_, ?_⟩
    · simp only [F]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]; grind
    · intro e he
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
      rw [mem_edgeFinset]
      rcases he with rfl | rfl | rfl | rfl <;> assumption
  · let A : Finset (V × V) := (univ : Finset G.Dart).image Dart.toProd
    have hA : A.card = 2 * G.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ Dart.toProd_injective, Finset.card_univ,
        G.dart_card_eq_twice_card_edges]
    have hmemA : ∀ x y, G.Adj x y → (x, y) ∈ A := fun x y h =>
      Finset.mem_image.mpr ⟨⟨(x, y), h⟩, Finset.mem_univ _, rfl⟩
    calc (Tup.image F).card ≤ Tup.card := Finset.card_image_le
      _ ≤ (A ×ˢ A).card := by
        apply Finset.card_le_card_of_injOn (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
        · intro t ht
          simp only [Tup, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
          exact ⟨hmemA _ _ ht.1, hmemA _ _ ht.2.2.1⟩
        · intro x _ y _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
          ext <;> assumption
      _ = (2 * G.edgeFinset.card) ^ 2 := by rw [Finset.card_product, hA, sq]
  · intro a b c d hab hbc hcd hda hac hbd
    exact Finset.mem_image.mpr ⟨(a, b, c, d), by simp [Tup, *], rfl⟩

/-- Ash's weighted-average lemma (c_78a2b534feed), inlined. -/
lemma key {α : Type*} [DecidableEq α] (E B : Finset α) (hB : B ⊆ E) (p : ℝ) :
    ∑ S ∈ E.powerset, (if B ⊆ S then p ^ S.card * (1-p)^(E.card - S.card) else 0) = p ^ B.card := by
  have h := Finset.prod_add (fun _ => p) (fun e => if e ∈ B then (0:ℝ) else 1 - p) E
  have lhs : ∏ e ∈ E, (p + if e ∈ B then (0:ℝ) else 1-p) = p ^ B.card := by
    have : ∀ e ∈ E, (p + if e ∈ B then (0:ℝ) else 1-p) = if e ∈ B then p else 1 := by
      intro e _; split_ifs <;> ring
    rw [Finset.prod_congr rfl this, Finset.prod_ite_mem, Finset.prod_const]
    rw [Finset.inter_eq_right.mpr hB]
  rw [← lhs, h]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_powerset] at hS
  simp only [Finset.prod_const]
  split_ifs with hBS
  · congr 1
    have hc : (E \ S).card = E.card - S.card := Finset.card_sdiff_of_subset hS
    rw [← hc, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro e he
    rw [Finset.mem_sdiff] at he
    rw [if_neg (fun h => he.2 (hBS h))]
  · rw [Finset.not_subset] at hBS
    obtain ⟨e, heB, heS⟩ := hBS
    have h0 : ∏ i ∈ E \ S, (if i ∈ B then (0:ℝ) else 1 - p) = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hB heB, heS⟩) (if_pos heB)
    rw [h0, mul_zero]

lemma exists_good {α ι : Type*} [DecidableEq α] (E : Finset α) (T : Finset ι) (B : ι → Finset α)
    (hB : ∀ t ∈ T, B t ⊆ E ∧ (B t).card = 4) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ S ⊆ E, p * E.card - T.card * p ^ 4 ≤
      (S.card : ℝ) - ((T.filter (fun t => B t ⊆ S)).card : ℝ) := by
  set w : Finset α → ℝ := fun S => p ^ S.card * (1-p)^(E.card - S.card) with hw
  have hsum1 : ∑ S ∈ E.powerset, w S = 1 := by
    simp only [hw]
    rw [Finset.sum_pow_mul_eq_add_pow]; norm_num
  have hcard : ∑ S ∈ E.powerset, w S * (S.card : ℝ) = p * E.card := by
    have : ∀ S ∈ E.powerset, w S * (S.card : ℝ) =
        ∑ e ∈ E, (if ({e} : Finset α) ⊆ S then w S else 0) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      simp only [Finset.singleton_subset_iff]
      rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hS, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    have : ∀ e ∈ E, ∑ S ∈ E.powerset, (if ({e} : Finset α) ⊆ S then w S else 0) = p := by
      intro e he
      have := key E {e} (Finset.singleton_subset_iff.mpr he) p
      simpa [hw] using this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbad : ∑ S ∈ E.powerset, w S * ((T.filter (fun t => B t ⊆ S)).card : ℝ) = T.card * p ^ 4 := by
    have : ∀ S ∈ E.powerset, w S * ((T.filter (fun t => B t ⊆ S)).card : ℝ) =
        ∑ t ∈ T, (if B t ⊆ S then w S else 0) := by
      intro S _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    have : ∀ t ∈ T, ∑ S ∈ E.powerset, (if B t ⊆ S then w S else 0) = p ^ 4 := by
      intro t ht
      have := key E (B t) (hB t ht).1 p
      rw [(hB t ht).2] at this
      simpa [hw] using this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hne : E.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset E⟩
  have hle : ∑ S ∈ E.powerset, w S * (p * E.card - T.card * p ^ 4) ≤
      ∑ S ∈ E.powerset, w S * ((S.card : ℝ) - ((T.filter (fun t => B t ⊆ S)).card : ℝ)) := by
    rw [← Finset.sum_mul, hsum1]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, hcard, hbad]
    linarith
  obtain ⟨S, hS, hSle⟩ := Finset.exists_le_of_sum_le hne hle
  refine ⟨S, Finset.mem_powerset.mp hS, ?_⟩
  have hwpos : 0 < w S := by
    simp only [hw]
    exact mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)
  exact le_of_mul_le_mul_left hSle hwpos

/-- Deletion step: from a set with few complete 4-sets, delete one element per bad 4-set. -/
lemma delete {α : Type*} [DecidableEq α] (E : Finset α) (Q : Finset (Finset α))
    (hQ : ∀ q ∈ Q, q.card = 4 ∧ q ⊆ E) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ S ⊆ E, (∀ q ∈ Q, ¬ q ⊆ S) ∧ p * E.card - Q.card * p ^ 4 ≤ (S.card : ℝ) := by
  obtain ⟨S, hSE, hS⟩ := exists_good E Q id (fun q hq => ⟨(hQ q hq).2, (hQ q hq).1⟩) p hp0 hp1
  let B := Q.filter (fun q => id q ⊆ S)
  have hpos : ∀ q ∈ B, q.Nonempty := fun q hq =>
    Finset.card_pos.mp (by rw [(hQ q (Finset.mem_filter.mp hq).1).1]; norm_num)
  let R := B.attach.image (fun q => (hpos q.1 q.2).choose)
  have hR : R.card ≤ B.card := Finset.card_image_le.trans (by simp)
  refine ⟨S \ R, Finset.sdiff_subset.trans hSE, ?_, ?_⟩
  · intro q hq h
    have hb : q ∈ B := Finset.mem_filter.mpr ⟨hq, h.trans Finset.sdiff_subset⟩
    have hm := h (hpos q hb).choose_spec
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨⟨q, hb⟩, Finset.mem_attach _ _, rfl⟩)
  · have h1 : S.card ≤ (S \ R).card + R.card := by
      have := Finset.card_le_card (show S ⊆ (S \ R) ∪ R from by
        intro i hi; by_cases hr : i ∈ R <;> simp [hi, hr])
      exact this.trans (Finset.card_union_le _ _)
    have h2 : (S.card : ℝ) - B.card ≤ (S \ R).card := by
      have : S.card ≤ (S \ R).card + B.card := by omega
      have : (S.card : ℝ) ≤ (S \ R).card + B.card := by exact_mod_cast this
      linarith
    exact hS.trans h2

theorem main {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ H ≤ G, (cycleGraph 4).Free H ∧
      (1/4 : ℝ) * (G.edgeSet.ncard : ℝ) ^ (2 / 3 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  classical
  have hcount : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | hpos
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · rintro ⟨g⟩
      exact (g.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)).elim
    · rw [hcount, h0]; norm_num
  obtain ⟨Q, hQ, hQc, hQmem⟩ := graph_part G
  set m : ℝ := (G.edgeFinset.card : ℝ) with hmdef
  have hm : 1 ≤ m := by rw [hmdef]; exact_mod_cast hpos
  set x : ℝ := m ^ (1/3 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hm (by norm_num)
  have hx3 : x ^ 3 = m := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hx2 : x ^ 2 = m ^ (2/3 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  set p : ℝ := 1 / (2 * x) with hp
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one (by linarith)]; linarith
  obtain ⟨S, hSE, hSQ, hS⟩ := delete G.edgeFinset Q hQ p hp0 hp1
  refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), ?_, ?_, ?_⟩
  · intro a b h
    rw [fromEdgeSet_adj] at h
    exact (mem_edgeFinset.mp (hSE h.1))
  · rintro ⟨g⟩
    have ad : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → s(g i, g j) ∈ S := by
      intro i j h
      have := g.toHom.map_adj h
      rw [fromEdgeSet_adj] at this
      exact this.1
    have gG : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (g i) (g j) := fun i j h =>
      mem_edgeFinset.mp (hSE (ad i j h))
    have hq := hQmem (g 0) (g 1) (g 2) (g 3) (gG 0 1 (by decide)) (gG 1 2 (by decide))
      (gG 2 3 (by decide)) (gG 3 0 (by decide))
      (fun h => absurd (g.injective h) (by decide)) (fun h => absurd (g.injective h) (by decide))
    apply hSQ _ hq
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ad 0 1 (by decide)
    · exact ad 1 2 (by decide)
    · exact ad 2 3 (by decide)
    · exact ad 3 0 (by decide)
  · have hH : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet.ncard = S.card := by
      rw [edgeSet_fromEdgeSet]
      have : (S : Set (Sym2 V)) \ Sym2.diagSet = (S : Set (Sym2 V)) := by
        ext e
        constructor
        · exact fun h => h.1
        · intro he
          exact ⟨he, fun hd => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hSE he)) hd⟩
      rw [this, Set.ncard_coe_finset]
    rw [hH, hcount, ← hmdef, ← hx2]
    have hQr : (Q.card : ℝ) ≤ 4 * m ^ 2 := by
      have : (Q.card : ℝ) ≤ ((2 * G.edgeFinset.card) ^ 2 : ℕ) := by exact_mod_cast hQc
      rw [hmdef]; push_cast at this; linarith
    have key : p * m - 4 * m ^ 2 * p ^ 4 = 1/4 * x ^ 2 := by
      rw [← hx3, hp]; field_simp; ring
    have : p * m - Q.card * p ^ 4 ≥ p * m - 4 * m ^ 2 * p ^ 4 := by
      have := mul_le_mul_of_nonneg_right hQr (by positivity : (0:ℝ) ≤ p ^ 4)
      linarith
    linarith

end Cedar

theorem Submission.result : type_of% @Erdos1008.erdos_1008 :=
  ⟨1/4, by norm_num, fun _ _ G => Cedar.main G⟩
