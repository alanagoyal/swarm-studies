import FormalConjectures.ErdosProblems.«639»

/-!
# Proof of Erdős Problem 639

We prove that for every sufficiently large `n` (specifically, all `n ≥ 22`), any 2-coloring of the
edges of `K_n` has at most `n^2 / 4` edges that do not lie in a monochromatic triangle.
-/

open Filter SimpleGraph Finset

namespace Erdos639Proof

open Classical

private def uncoveredGraph {n : ℕ} (C : Sym2 (Fin n) → Fin 2) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C s(x, y) ∧ C s(y, z) = C s(x, y)
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rintro ⟨z, hzy, hzx, h1, h2⟩
    have hxy : s(y, x) = s(x, y) := Sym2.eq_swap
    exact h ⟨z, hzx, hzy, h2.trans (congrArg C hxy), h1.trans (congrArg C hxy)⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => h rfl⟩

private lemma edgeSet_uncoveredGraph {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (uncoveredGraph C).edgeSet =
      {e : Sym2 (Fin n) | ¬e.IsDiag ∧
        ∀ x y : Fin n, e = s(x, y) →
          ¬∃ z, z ≠ x ∧ z ≠ y ∧ C s(x, z) = C e ∧ C s(y, z) = C e} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, uncoveredGraph, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨hne, fun x' y' heq => ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · rintro ⟨z, hzy, hzx, h1, h2⟩
        exact h ⟨z, hzx, hzy, h2, h1⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, h x y rfl⟩

private lemma mantel {n : ℕ} (G : SimpleGraph (Fin n))
    (htf : ∀ u v w : Fin n, G.Adj u v → G.Adj u w → ¬G.Adj v w) :
    G.edgeFinset.card ≤ n ^ 2 / 4 := by
  have hdeg_sum : ∀ u v : Fin n, G.Adj u v → G.degree u + G.degree v ≤ n := by
    intro u v huv
    have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact htf u v w huv hwu hwv
    calc G.degree u + G.degree v
        = (G.neighborFinset u).card + (G.neighborFinset v).card := rfl
      _ = (G.neighborFinset u ∪ G.neighborFinset v).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hsum_sq : 2 * ∑ u : Fin n, G.degree u ^ 2 ≤ 2 * n * G.edgeFinset.card := by
    have h1 : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
        ≤ ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, n := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact hdeg_sum u v hv
    have h2 : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, n = 2 * n * G.edgeFinset.card := by
      simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      rw [← Finset.sum_mul, SimpleGraph.sum_degrees_eq_twice_card_edges]
      ring
    have h3 : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, G.degree u = ∑ u : Fin n, G.degree u ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
    have h4 : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : Fin n, G.degree v ^ 2 := by
      calc ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree v
          = ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then G.degree v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext v; simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ v : Fin n, ∑ u : Fin n, if G.Adj u v then G.degree v else 0 := Finset.sum_comm
        _ = ∑ v : Fin n, ∑ _u ∈ G.neighborFinset v, G.degree v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
        _ = ∑ v : Fin n, G.degree v ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
    have hsplit : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v)
        = 2 * ∑ u : Fin n, G.degree u ^ 2 := by
      simp only [Finset.sum_add_distrib]
      rw [h3, h4]
      ring
    linarith
  have hcs : (∑ u : Fin n, G.degree u) ^ 2 ≤ n * ∑ u : Fin n, G.degree u ^ 2 := by
    have h2 : 2 * (∑ u : Fin n, G.degree u) ^ 2 ≤ 2 * (n * ∑ u : Fin n, G.degree u ^ 2) := by
      have hpair : ∀ u v : Fin n, 2 * (G.degree u * G.degree v) ≤ G.degree u ^ 2 + G.degree v ^ 2 := by
        intro u v
        zify
        nlinarith [sq_nonneg ((G.degree u : ℤ) - G.degree v)]
      calc 2 * (∑ u : Fin n, G.degree u) ^ 2
          = ∑ u : Fin n, ∑ v : Fin n, 2 * (G.degree u * G.degree v) := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ u : Fin n, ∑ v : Fin n, (G.degree u ^ 2 + G.degree v ^ 2) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair u v
        _ = 2 * (n * ∑ u : Fin n, G.degree u ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
            rw [← Finset.mul_sum]
            ring
    omega
  have hhand : ∑ u : Fin n, G.degree u = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hsq : ∑ u : Fin n, G.degree u ^ 2 ≤ n * G.edgeFinset.card := by linarith
  have h4 : 4 * G.edgeFinset.card * G.edgeFinset.card ≤ n ^ 2 * G.edgeFinset.card := by
    calc 4 * G.edgeFinset.card * G.edgeFinset.card
        = (2 * G.edgeFinset.card) ^ 2 := by ring
      _ = (∑ u : Fin n, G.degree u) ^ 2 := by rw [hhand]
      _ ≤ n * ∑ u : Fin n, G.degree u ^ 2 := hcs
      _ ≤ n * (n * G.edgeFinset.card) := Nat.mul_le_mul_left n hsq
      _ = n ^ 2 * G.edgeFinset.card := by ring
  have hbound : 4 * G.edgeFinset.card ≤ n ^ 2 := by
    by_cases he : G.edgeFinset.card = 0
    · simp [he]
    · exact Nat.le_of_mul_le_mul_right h4 (Nat.pos_of_ne_zero he)
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)

private lemma fin2_of_ne {a b c : Fin 2} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma triangle_apex {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
    {u v w : Fin n}
    (huv : (uncoveredGraph C).Adj u v)
    (huw : (uncoveredGraph C).Adj u w)
    (hvw : (uncoveredGraph C).Adj v w) :
    ∃ (a b d : Fin n) (c c' : Fin 2),
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      (uncoveredGraph C).Adj a b ∧ (uncoveredGraph C).Adj a d ∧ (uncoveredGraph C).Adj b d ∧
      C s(a, b) = c ∧ C s(a, d) = c ∧ C s(b, d) = c' ∧ c ≠ c' := by
  have hne_uv : u ≠ v := huv.1
  have hne_uw : u ≠ w := huw.1
  have hne_vw : v ≠ w := hvw.1
  have hnot_mono : ¬(C s(u, w) = C s(u, v) ∧ C s(v, w) = C s(u, v)) := by
    rintro ⟨h1, h2⟩
    exact huv.2 ⟨w, hne_uw.symm, hne_vw.symm, h1, h2⟩
  by_cases h1 : C s(u, v) = C s(u, w)
  · have hne : C s(u, v) ≠ C s(v, w) := fun heq => hnot_mono ⟨h1.symm, heq.symm⟩
    exact ⟨u, v, w, C s(u, v), C s(v, w), hne_uv, hne_uw, hne_vw, huv, huw, hvw, rfl, h1.symm, rfl, hne⟩
  · by_cases h2 : C s(u, v) = C s(v, w)
    · have hne : C s(u, v) ≠ C s(u, w) := h1
      have hvu : (uncoveredGraph C).Adj v u := huv.symm
      have hvu_c : C s(v, u) = C s(u, v) := congrArg C Sym2.eq_swap
      exact ⟨v, u, w, C s(u, v), C s(u, w), hne_uv.symm, hne_vw, hne_uw, hvu, hvw, huw,
        hvu_c, h2.symm, rfl, hne⟩
    · have h3 : C s(u, w) = C s(v, w) := by
        have ha := fin2_of_ne h1 (c := C s(v, w)) (Ne.symm h2)
        exact ha.symm
      have hwu : (uncoveredGraph C).Adj w u := huw.symm
      have hwv : (uncoveredGraph C).Adj w v := hvw.symm
      have hwu_c : C s(w, u) = C s(u, w) := congrArg C Sym2.eq_swap
      have hwv_c : C s(w, v) = C s(u, w) := (congrArg C Sym2.eq_swap).trans h3.symm
      exact ⟨w, u, v, C s(u, w), C s(u, v), hne_uw.symm, hne_vw.symm, hne_uv, hwu, hwv, huv,
        hwu_c, hwv_c, rfl, Ne.symm h1⟩

private lemma apex_color_outside {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
    {a b d : Fin n} {c c' : Fin 2}
    (hab : (uncoveredGraph C).Adj a b)
    (had : (uncoveredGraph C).Adj a d)
    (hbd : (uncoveredGraph C).Adj b d)
    (hcab : C s(a, b) = c) (hcad : C s(a, d) = c) (hcbd : C s(b, d) = c') (hcc' : c ≠ c')
    {z : Fin n} (hza : z ≠ a) (hzb : z ≠ b) (hzd : z ≠ d) :
    C s(a, z) = c' := by
  by_contra hne
  have hcaz : C s(a, z) = c := fin2_of_ne hcc'.symm hne
  have hcbz : C s(b, z) = c' := by
    by_contra hne_b
    have hcbz_c : C s(b, z) = c := fin2_of_ne hcc'.symm hne_b
    exact hab.2 ⟨z, hza, hzb, hcaz.trans hcab.symm, hcbz_c.trans hcab.symm⟩
  have hcdz : C s(d, z) = c' := by
    by_contra hne_d
    have hcdz_c : C s(d, z) = c := fin2_of_ne hcc'.symm hne_d
    exact had.2 ⟨z, hza, hzd, hcaz.trans hcad.symm, hcdz_c.trans hcad.symm⟩
  exact hbd.2 ⟨z, hzb, hzd, hcbz.trans hcbd.symm, hcdz.trans hcbd.symm⟩

private lemma delete_vertex_bound {m : ℕ} (C : Sym2 (Fin (m + 1)) → Fin 2) (u : Fin (m + 1)) :
    let C' : Sym2 (Fin m) → Fin 2 := fun e => C (e.map u.succAbove)
    (uncoveredGraph C).edgeFinset.card ≤
      (uncoveredGraph C').edgeFinset.card + (uncoveredGraph C).degree u := by
  intro C'
  set H := uncoveredGraph C
  set H' := uncoveredGraph C'
  have hsub : H.edgeFinset ⊆ H'.edgeFinset.image (Sym2.map u.succAbove) ∪ H.incidenceFinset u := by
    intro e he
    rw [Finset.mem_union]
    by_cases hu : u ∈ e
    · right
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨SimpleGraph.mem_edgeFinset.mp he, hu⟩
    · left
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
        have hxu : x ≠ u := fun h => hu (by rw [h]; exact Sym2.mem_mk_left u y)
        have hyu : y ≠ u := fun h => hu (by rw [h]; exact Sym2.mem_mk_right x u)
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hxu
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hyu
        rw [Finset.mem_image]
        refine ⟨s(i, j), ?_, by simp [hi, hj]⟩
        rw [SimpleGraph.mem_edgeFinset]
        have hij_ne : i ≠ j := fun hij => hxy.1 (by rw [← hi, ← hj, hij])
        refine ⟨hij_ne, ?_⟩
        rintro ⟨k, hki, hkj, h1, h2⟩
        apply hxy.2
        refine ⟨u.succAbove k, ?_, ?_, ?_, ?_⟩
        · rw [← hi]; exact fun h => hki (Fin.succAbove_right_injective h)
        · rw [← hj]; exact fun h => hkj (Fin.succAbove_right_injective h)
        · simpa [C', hi, hj] using h1
        · simpa [C', hi, hj] using h2
  calc H.edgeFinset.card
      ≤ (H'.edgeFinset.image (Sym2.map u.succAbove) ∪ H.incidenceFinset u).card :=
        Finset.card_le_card hsub
    _ ≤ (H'.edgeFinset.image (Sym2.map u.succAbove)).card + (H.incidenceFinset u).card :=
        Finset.card_union_le _ _
    _ ≤ H'.edgeFinset.card + H.degree u := by
        rw [SimpleGraph.card_incidenceFinset_eq_degree]
        exact Nat.add_le_add_right Finset.card_image_le _

private def bound (n : ℕ) : ℕ := max (n ^ 2 / 4) (2 * n + 75)

private lemma bound_step (m : ℕ) (hm : 15 ≤ m) : bound m + 2 ≤ bound (m + 1) := by
  unfold bound
  rcases le_total (m ^ 2 / 4) (2 * m + 75) with h | h
  · rw [max_eq_right h]
    exact le_max_of_le_right (by omega)
  · rw [max_eq_left h]
    apply le_max_of_le_left
    have h1 : m ^ 2 / 4 + 2 = (m ^ 2 + 8) / 4 := by omega
    rw [h1]
    exact Nat.div_le_div_right (by nlinarith)

private lemma card_edgeFinset_le_bound :
    ∀ (n : ℕ) (C : Sym2 (Fin n) → Fin 2), (uncoveredGraph C).edgeFinset.card ≤ bound n := by
  intro n
  induction n with
  | zero =>
    intro C
    have hemp : (uncoveredGraph C).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x _ => exact Fin.elim0 x
    simp [hemp, bound]
  | succ m ih =>
    intro C
    set H := uncoveredGraph C
    by_cases hsmall : m + 1 < 16
    · have htop : H.edgeFinset.card ≤ (m + 1).choose 2 := by
        calc H.edgeFinset.card
            ≤ (⊤ : SimpleGraph (Fin (m + 1))).edgeFinset.card :=
              Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
          _ = (Fintype.card (Fin (m + 1))).choose 2 :=
              SimpleGraph.card_edgeFinset_top_eq_card_choose_two
          _ = (m + 1).choose 2 := by rw [Fintype.card_fin]
      have hm' : m < 15 := by omega
      have hch : (m + 1).choose 2 ≤ 2 * (m + 1) + 75 := by
        interval_cases m <;> decide
      exact htop.trans (hch.trans (le_max_right _ _))
    · have hm : 15 ≤ m := by omega
      by_cases htri : ∃ u v w : Fin (m + 1), H.Adj u v ∧ H.Adj u w ∧ H.Adj v w
      · rcases htri with ⟨u, v, w, huv, huw, hvw⟩
        obtain ⟨a, b, d, c, c', hab_ne, had_ne, hbd_ne, hab, had, hbd, hcab, hcad, hcbd, hcc'⟩ :=
          triangle_apex C huv huw hvw
        have hout : ∀ {z : Fin (m + 1)}, z ≠ a → z ≠ b → z ≠ d → C s(a, z) = c' :=
          fun {_} => apex_color_outside C hab had hbd hcab hcad hcbd hcc'
        by_cases hI : ∃ z₀ : Fin (m + 1), z₀ ≠ a ∧ z₀ ≠ b ∧ z₀ ≠ d ∧ H.Adj a z₀
        · rcases hI with ⟨z₀, hza, hzb, hzd, haz₀⟩
          have hcaz₀ : C s(a, z₀) = c' := hout hza hzb hzd
          have hz₀_col : ∀ x : Fin (m + 1), x ≠ a → x ≠ b → x ≠ d → x ≠ z₀ → C s(z₀, x) = c := by
            intro x hxa hxb hxd hxz₀
            have hcax : C s(a, x) = c' := hout hxa hxb hxd
            by_contra hne
            have hczx : C s(z₀, x) = c' := fin2_of_ne hcc' hne
            exact haz₀.2 ⟨x, hxa, hxz₀, hcax.trans hcaz₀.symm, hczx.trans hcaz₀.symm⟩
          let S : Finset (Fin (m + 1)) := {a, b, d, z₀}
          have hcover : ∀ x y : Fin (m + 1), H.Adj x y → x ∈ S ∨ y ∈ S := by
            intro x y hxy
            by_contra hneither
            push Not at hneither
            rcases hneither with ⟨hxS, hyS⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hxS hyS
            rcases hxS with ⟨hxa, hxb, hxd, hxz₀⟩
            rcases hyS with ⟨hya, hyb, hyd, hyz₀⟩
            by_cases hcol : C s(x, y) = c'
            · have hcax : C s(x, a) = c' := (congrArg C Sym2.eq_swap).trans (hout hxa hxb hxd)
              have hcay : C s(y, a) = c' := (congrArg C Sym2.eq_swap).trans (hout hya hyb hyd)
              exact hxy.2 ⟨a, Ne.symm hxa, Ne.symm hya, hcax.trans hcol.symm, hcay.trans hcol.symm⟩
            · have hcol_c : C s(x, y) = c := fin2_of_ne hcc'.symm hcol
              have hczx : C s(x, z₀) = c :=
                (congrArg C Sym2.eq_swap).trans (hz₀_col x hxa hxb hxd hxz₀)
              have hczy : C s(y, z₀) = c :=
                (congrArg C Sym2.eq_swap).trans (hz₀_col y hya hyb hyd hyz₀)
              exact hxy.2 ⟨z₀, Ne.symm hxz₀, Ne.symm hyz₀, hczx.trans hcol_c.symm, hczy.trans hcol_c.symm⟩
          have hsub : H.edgeFinset ⊆ S.biUnion (fun v => H.incidenceFinset v) := by
            intro e he
            induction e using Sym2.ind with
            | _ x y =>
              rw [Finset.mem_biUnion]
              rcases hcover x y (SimpleGraph.mem_edgeFinset.mp he) with hx | hy
              · refine ⟨x, hx, ?_⟩
                rw [SimpleGraph.mem_incidenceFinset]
                exact ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_left x y⟩
              · refine ⟨y, hy, ?_⟩
                rw [SimpleGraph.mem_incidenceFinset]
                exact ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_right x y⟩
          have hcard : H.edgeFinset.card ≤ 4 * (m + 1) := by
            calc H.edgeFinset.card
                ≤ (S.biUnion (fun v => H.incidenceFinset v)).card := Finset.card_le_card hsub
              _ ≤ ∑ v ∈ S, (H.incidenceFinset v).card := Finset.card_biUnion_le
              _ ≤ ∑ _v ∈ S, (m + 1) := by
                  refine Finset.sum_le_sum fun v _ => ?_
                  calc (H.incidenceFinset v).card
                      = H.degree v := SimpleGraph.card_incidenceFinset_eq_degree H v
                    _ = (H.neighborFinset v).card := rfl
                    _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ _
                    _ = m + 1 := Fintype.card_fin (m + 1)
              _ = S.card * (m + 1) := by simp
              _ ≤ 4 * (m + 1) := by
                  apply Nat.mul_le_mul_right
                  have h1 : S.card ≤ ({b, d, z₀} : Finset (Fin (m + 1))).card + 1 :=
                    Finset.card_insert_le a {b, d, z₀}
                  have h2 : ({b, d, z₀} : Finset (Fin (m + 1))).card ≤
                      ({d, z₀} : Finset (Fin (m + 1))).card + 1 :=
                    Finset.card_insert_le b {d, z₀}
                  have h3 : ({d, z₀} : Finset (Fin (m + 1))).card ≤
                      ({z₀} : Finset (Fin (m + 1))).card + 1 :=
                    Finset.card_insert_le d {z₀}
                  have h4 : ({z₀} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton z₀
                  omega
          have h4le : 4 * (m + 1) ≤ (m + 1) ^ 2 / 4 := by
            refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
            nlinarith
          exact hcard.trans (h4le.trans (le_max_left _ _))
        · push Not at hI
          have hdeg : H.degree a ≤ 2 := by
            have hsub : H.neighborFinset a ⊆ {b, d} := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset] at hz
              rw [Finset.mem_insert, Finset.mem_singleton]
              by_contra hbd'
              push Not at hbd'
              exact hI z hz.1.symm hbd'.1 hbd'.2 hz
            calc H.degree a
                = (H.neighborFinset a).card := rfl
              _ ≤ ({b, d} : Finset (Fin (m + 1))).card := Finset.card_le_card hsub
              _ ≤ 2 := by
                  calc ({b, d} : Finset (Fin (m + 1))).card
                      ≤ ({d} : Finset (Fin (m + 1))).card + 1 := Finset.card_insert_le b {d}
                    _ = 2 := by simp
          have hdel : H.edgeFinset.card ≤
              (uncoveredGraph (fun e => C (e.map a.succAbove))).edgeFinset.card + H.degree a :=
            delete_vertex_bound C a
          have hih := ih (fun e => C (e.map a.succAbove))
          have hstep := bound_step m hm
          omega
      · push Not at htri
        have hmantel := mantel H htri
        exact hmantel.trans (le_max_left _ _)

end Erdos639Proof

theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  classical
  rw [Filter.eventually_atTop]
  refine ⟨22, fun n hn C => ?_⟩
  rw [← Erdos639Proof.edgeSet_uncoveredGraph C]
  have hncard : (Erdos639Proof.uncoveredGraph C).edgeSet.ncard =
      (Erdos639Proof.uncoveredGraph C).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard]
  have h1 := Erdos639Proof.card_edgeFinset_le_bound n C
  have h2 : 2 * n + 75 ≤ n ^ 2 / 4 := by
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    nlinarith
  exact h1.trans (max_le le_rfl h2)