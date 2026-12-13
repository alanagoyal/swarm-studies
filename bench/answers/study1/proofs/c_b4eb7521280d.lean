import FormalConjectures.ErdosProblems.«639»

namespace ProverB

variable {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
abbrev U (x y : Fin n) := s(x,y) ∈ Erdos639.uncoveredEdges C

private lemma block {x y z : Fin n} (h : U C x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : C s(x,z) = C s(x,y)) : C s(y,z) ≠ C s(x,y) := by
  intro hy
  exact h.2 x y rfl ⟨z,hzx,hzy,hx,hy⟩

private lemma same_of_other {p q r : Fin 2} (hp : p ≠ r) (hq : q ≠ r) : p = q := by
  omega

theorem center_color {a b c x : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (h1 : C s(a,b) = C s(b,c)) (h2 : C s(a,c) ≠ C s(a,b))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    C s(b,x) = C s(a,c) := by
  apply same_of_other _ h2
  intro h
  have ha : C s(a,x) ≠ C s(a,b) := by
    intro hh
    exact block C hab xa xb hh h
  have hc := block C hbc xb xc (h.trans h1)
  have hax := same_of_other ha h2
  have hcx := same_of_other (p := C s(c,x)) (r := C s(a,b)) (by rwa [h1]) h2
  exact block C hac xa xc hax hcx

private lemma reversedBlock {x y z : Fin n} (h : U C x y) (zx : x ≠ z) (zy : y ≠ z)
    (hx : C s(z,x) = C s(x,y)) (hy : C s(z,y) = C s(x,y)) : False := by
  exact block C h zx.symm zy.symm ((congrArg C Sym2.eq_swap).trans hx)
    ((congrArg C Sym2.eq_swap).trans hy)

theorem outside_bipartite {a b c x y : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (h1 : C s(a,b) = C s(b,c)) (h2 : C s(a,c) ≠ C s(a,b))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (hxy : U C x y) :
    C s(x,y) = C s(a,b) ∧ C s(a,x) ≠ C s(a,y) := by
  have hx := center_color C hab hbc hac h1 h2 xa xb xc
  have hy := center_color C hab hbc hac h1 h2 ya yb yc
  have hh : C s(x,y) = C s(a,b) := by
    apply same_of_other _ h2.symm
    intro he
    exact reversedBlock C hxy xb yb (hx.trans he.symm) (hy.trans he.symm)
  refine ⟨hh, ?_⟩
  intro he
  by_cases ha : C s(a,x) = C s(a,b)
  · exact reversedBlock C hxy xa ya (ha.trans hh.symm) (he.symm.trans (ha.trans hh.symm))
  · have hax := same_of_other ha h2
    have hcx := block C hac xa xc hax
    have hcy := block C hac ya yc (he.symm.trans hax)
    exact reversedBlock C hxy xc yc ((same_of_other hcx h2.symm).trans hh.symm)
      ((same_of_other hcy h2.symm).trans hh.symm)

private lemma uneq {x y : Fin n} (h : U C x y) : x ≠ y := by
  intro hxy
  subst y
  exact h.1 (by simp)

theorem center_neighbors {a b c x y d : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (h1 : C s(a,b) = C s(b,c)) (h2 : C s(a,c) ≠ C s(a,b))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (hxy : U C x y) (hd : U C b d) :
    d ∈ ({a,c,x,y} : Finset (Fin n)) := by
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨da, dc, dx, dy⟩ := hn
  have db := (uneq C hd).symm
  have hbd := center_color C hab hbc hac h1 h2 da db dc
  have hbx := center_color C hab hbc hac h1 h2 xa xb xc
  have hby := center_color C hab hbc hac h1 h2 ya yb yc
  have hx := block C hd xb (Ne.symm dx) (hbx.trans hbd.symm)
  have hy := block C hd yb (Ne.symm dy) (hby.trans hbd.symm)
  have he := (outside_bipartite C hab hbc hac h1 h2 xa xb xc ya yb yc hxy).1
  have hc : C s(x,y) ≠ C s(b,d) := by simpa only [he,hbd] using h2.symm
  exact reversedBlock C hxy (Ne.symm dx) (Ne.symm dy) (same_of_other hx hc) (same_of_other hy hc)


private lemma flip {x y : Fin n} (h : U C x y) : U C y x := by
  unfold U at *
  rwa [Sym2.eq_swap]

private noncomputable def nbr (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := by
  classical
  exact S.filter (U C x)

@[simp] private lemma mem_nbr {S : Finset (Fin n)} {x y : Fin n} :
    y ∈ nbr C S x ↔ y ∈ S ∧ U C x y := by classical simp [nbr]

private noncomputable def stars (A S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact A.biUnion (fun x => (nbr C S x).image (fun y => s(x,y)))

private lemma in_star {A S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ A) (hy : y ∈ S) (hu : U C x y) : s(x,y) ∈ stars C A S := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨x,hx, Finset.mem_image.mpr ⟨y,(mem_nbr C).mpr ⟨hy,hu⟩,rfl⟩⟩

private lemma star_bound (A S : Finset (Fin n)) (D : ℕ)
    (h : ∀ x ∈ A, (nbr C S x).card ≤ D) : (stars C A S).card ≤ A.card * D := by
  classical
  calc
    _ ≤ ∑ x ∈ A, ((nbr C S x).image (fun y => s(x,y))).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, D := Finset.sum_le_sum fun x hx => Finset.card_image_le.trans (h x hx)
    _ = _ := by simp

private lemma bound_by {F : Finset (Sym2 (Fin n))}
    (h : ∀ x y, U C x y → s(x,y) ∈ F) : (Erdos639.uncoveredEdges C).ncard ≤ F.card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ F.finite_toSet
  intro e
  induction e using Sym2.inductionOn with
  | _ x y => exact h x y

private lemma isolated_triangle_bound {a b c : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (h1 : C s(a,b) = C s(b,c)) (h2 : C s(a,c) ≠ C s(a,b))
    (hb : 5 ≤ (nbr C Finset.univ b).card) :
    (Erdos639.uncoveredEdges C).ncard ≤ 3*n := by
  classical
  let T : Finset (Fin n) := {a,b,c}
  have hcov : ∀ x y, U C x y → s(x,y) ∈ stars C T Finset.univ := by
    intro x y hu
    by_cases hx : x ∈ T
    · exact in_star C hx (Finset.mem_univ _) hu
    by_cases hy : y ∈ T
    · rw [Sym2.eq_swap]
      exact in_star C hy (Finset.mem_univ _) (flip C hu)
    have X : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [T] using hx
    have Y : y ≠ a ∧ y ≠ b ∧ y ≠ c := by simpa [T] using hy
    have inc : nbr C Finset.univ b ⊆ {a,c,x,y} := by
      intro d hd
      exact center_neighbors C hab hbc hac h1 h2 X.1 X.2.1 X.2.2 Y.1 Y.2.1 Y.2.2 hu
        ((mem_nbr C).mp hd).2
    have hupp : ({a,c,x,y} : Finset (Fin n)).card ≤ 4 := by
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = _ := by simp
    exact False.elim (by have := (Finset.card_le_card inc).trans hupp; omega)
  have tcard : T.card ≤ 3 := by
    calc
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = _ := by simp
  apply (bound_by C hcov).trans
  apply (star_bound C T Finset.univ n ?_).trans (Nat.mul_le_mul_right n tcard)
  intro x _
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

private lemma two_same_bound {a b c : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (h1 : C s(a,b) = C s(b,c))
    (hb : 5 ≤ (nbr C Finset.univ b).card) :
    (Erdos639.uncoveredEdges C).ncard ≤ 3*n := by
  apply isolated_triangle_bound C hab hbc hac h1 _ hb
  intro h2
  exact block C hac (Ne.symm (uneq C hab)) (uneq C hbc) h2.symm
    ((congrArg C (Sym2.eq_swap : s(c,b) = s(b,c))).trans (h1.symm.trans h2.symm))

private lemma triangle_bound {a b c : Fin n}
    (hab : U C a b) (hbc : U C b c) (hac : U C a c)
    (ha : 5 ≤ (nbr C Finset.univ a).card)
    (hb : 5 ≤ (nbr C Finset.univ b).card)
    (hc : 5 ≤ (nbr C Finset.univ c).card) :
    (Erdos639.uncoveredEdges C).ncard ≤ 3*n := by
  by_cases h1 : C s(a,b) = C s(b,c)
  · exact two_same_bound C hab hbc hac h1 hb
  by_cases h2 : C s(a,b) = C s(a,c)
  · exact two_same_bound C (flip C hab) hac hbc
      ((congrArg C (Sym2.eq_swap : s(b,a) = s(a,b))).trans h2) ha
  · exact two_same_bound C hac (flip C hbc) hab ((same_of_other (Ne.symm h2) (Ne.symm h1)).trans
      (congrArg C (Sym2.eq_swap : s(b,c) = s(c,b)))) hc

private lemma eventually_bound (hn : 16 ≤ n) : (Erdos639.uncoveredEdges C).ncard ≤ n^2/4 := by
  classical
  let V : Finset (Fin n) := Finset.univ
  let H := V.filter fun x => 5 ≤ (nbr C V x).card
  let L := V \ H
  have hs : H ⊆ V := Finset.filter_subset _ _
  have hsum : L.card + H.card = n := by
    simpa [L,V] using Finset.card_sdiff_add_card_eq_card hs
  have hlow : (stars C L V).card ≤ L.card*4 := by
    apply star_bound
    intro x hx
    have hg := (Finset.mem_sdiff.mp hx).2
    simp [H,V] at hg
    simpa [V] using (show (nbr C Finset.univ x).card ≤ 4 by omega)
  by_cases small : (Erdos639.uncoveredEdges C).ncard ≤ 3*n
  · have h : 12*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith
  have indep : ∀ {p x y}, p ∈ H → x ∈ H → y ∈ H → U C p x → U C p y → ¬ U C x y := by
    intro p x y hp hx hy px py xy
    exact small (triangle_bound C px xy py (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2)
  by_cases hH : H.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image H (fun x => (nbr C H x).card) hH
    let N := nbr C H p
    let A := H \ N
    have hN : N ⊆ H := by intro x hx; exact ((mem_nbr C).mp hx).1
    have hsize : A.card + N.card = H.card := Finset.card_sdiff_add_card_eq_card hN
    have hhigh : (stars C A H).card ≤ A.card * N.card := by
      apply star_bound
      intro x hx
      exact hmax x (Finset.mem_sdiff.mp hx).1
    have cover : ∀ x y, U C x y → s(x,y) ∈ stars C L V ∪ stars C A H := by
      intro x y xy
      by_cases hx : x ∈ H
      · by_cases hy : y ∈ H
        · apply Finset.mem_union_right
          by_cases hxn : x ∈ N
          · have hyn : y ∉ N := by
              intro hyn
              exact indep hp hx hy ((mem_nbr C).mp hxn).2 ((mem_nbr C).mp hyn).2 xy
            rw [Sym2.eq_swap]
            exact in_star C (Finset.mem_sdiff.mpr ⟨hy,hyn⟩) hx (flip C xy)
          · exact in_star C (Finset.mem_sdiff.mpr ⟨hx,hxn⟩) hy xy
        · apply Finset.mem_union_left
          rw [Sym2.eq_swap]
          exact in_star C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hy⟩) (Finset.mem_univ _) (flip C xy)
      · exact Finset.mem_union_left _ (in_star C (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩)
          (Finset.mem_univ _) xy)
    have hc := (bound_by C cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hlow hhigh))
    rw [Nat.le_div_iff_mul_le (by decide)]
    zify at hn hsum hsize hc ⊢
    have hd : (n : ℤ)^2 - (H.card : ℤ)^2 = (L.card : ℤ)*(n+H.card) := by
      rw [← hsum]
      ring
    have hq : (H.card : ℤ)^2 ≥ 4*(A.card : ℤ)*N.card := by
      rw [← hsize]
      nlinarith [sq_nonneg ((A.card : ℤ) - N.card)]
    nlinarith [
      mul_nonneg (show 0 ≤ (L.card : ℤ) by positivity) (show 0 ≤ (n : ℤ) + H.card - 16 by omega)]
  · have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    have cov : ∀ x y, U C x y → s(x,y) ∈ stars C L V := by
      intro x y xy
      exact in_star C (by simp [L,he,V]) (Finset.mem_univ _) xy
    have hc := (bound_by C cov).trans hlow
    rw [Nat.le_div_iff_mul_le (by decide)]
    simp [he] at hsum
    have h := Nat.mul_le_mul_right n hn
    nlinarith

end ProverB

open Filter in
theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  intro C
  exact ProverB.eventually_bound C hn
