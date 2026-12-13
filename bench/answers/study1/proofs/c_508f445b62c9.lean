import FormalConjectures.ErdosProblems.«639»

/-! Local restrictions and counting estimates for an uncovered triangle. -/
namespace Submission

private theorem blocked {n : ℕ} {C : Sym2 (Fin n) → Fin 2}
    {i j k : Fin n} (h : s(i,j) ∈ Erdos639.uncoveredEdges C)
    (hi : k ≠ i) (hj : k ≠ j)
    (h₁ : C s(i,k) = C s(i,j)) (h₂ : C s(j,k) = C s(i,j)) : False :=
  h.2 i j rfl ⟨k, hi, hj, h₁, h₂⟩

private theorem spoke_colours : ∀ r s p q t : Fin 2, r ≠ s →
    (p = r → q = r → False) → (p = r → t = r → False) →
    (q = s → t = s → False) → p = s ∧ (q = r ∨ t = r) := by decide

private theorem spokes {n : ℕ} {C : Sym2 (Fin n) → Fin 2}
    {a b c x : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) :
    C s(a,x) = C s(b,c) ∧ (C s(b,x) = C s(a,b) ∨ C s(c,x) = C s(a,b)) := by
  have h₁ := blocked hab xa xb
  have h₂ := blocked hac xa xc
  have h₃ := blocked hbc xb xc
  rw [← same] at h₂
  exact spoke_colours _ _ _ _ _ diff h₁ h₂ h₃

private theorem pair_detail : ∀ r s q t u v e : Fin 2, r ≠ s →
    (q = r ∨ t = r) → (u = r ∨ v = r) →
    (s = e → s = e → False) →
    (q = e → u = e → False) → (t = e → v = e → False) →
    e = r ∧ ((q = r ∧ t = s ∧ u = s ∧ v = r) ∨
              (q = s ∧ t = r ∧ u = r ∧ v = s)) := by decide

theorem outside_pair {n : ℕ} {C : Sym2 (Fin n) → Fin 2}
    {a b c x y : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (hxy : s(x,y) ∈ Erdos639.uncoveredEdges C) : C s(x,y) = C s(a,b) ∧
    ((C s(b,x) = C s(a,b) ∧ C s(c,x) = C s(b,c) ∧
      C s(b,y) = C s(b,c) ∧ C s(c,y) = C s(a,b)) ∨
     (C s(b,x) = C s(b,c) ∧ C s(c,x) = C s(a,b) ∧
      C s(b,y) = C s(a,b) ∧ C s(c,y) = C s(b,c))) := by
  obtain ⟨hax, hx⟩ := spokes hab hac hbc same diff xa xb xc
  obtain ⟨hay, hy⟩ := spokes hab hac hbc same diff ya yb yc
  have h₁ := blocked hxy (Ne.symm xa) (Ne.symm ya)
  have h₂ := blocked hxy (Ne.symm xb) (Ne.symm yb)
  have h₃ := blocked hxy (Ne.symm xc) (Ne.symm yc)
  have flip (i j : Fin n) : C s(i,j) = C s(j,i) := congrArg C Sym2.eq_swap
  rw [flip x a, flip y a, hax, hay] at h₁
  rw [flip x b, flip y b] at h₂
  rw [flip x c, flip y c] at h₃
  exact pair_detail _ _ _ _ _ _ _ diff hx hy h₁ h₂ h₃


private theorem two_cases : ∀ p q t : Fin 2, p ≠ q → t = p ∨ t = q := by decide

theorem spoke_forces_star {n : ℕ} {C : Sym2 (Fin n) → Fin 2}
    {a b c x y z : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (yx : y ≠ x) (zx : z ≠ x)
    (hax : s(a,x) ∈ Erdos639.uncoveredEdges C) : s(y,z) ∉ Erdos639.uncoveredEdges C := by
  intro hyz
  have hx' := (spokes hab hac hbc same diff xa xb xc).1
  have leg (v : Fin n) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) (vx : v ≠ x) :
      C s(x,v) = C s(a,b) := by
    rcases two_cases _ _ (C s(x,v)) diff with h|h
    · exact h
    · exact False.elim (blocked hax va vx
        ((spokes hab hac hbc same diff va vb vc).1.trans hx'.symm) (h.trans hx'.symm))
  have hyz' := (outside_pair hab hac hbc same diff ya yb yc za zb zc hyz).1
  have flip (i j : Fin n) : C s(i,j) = C s(j,i) := congrArg C Sym2.eq_swap
  exact blocked hyz yx.symm zx.symm ((flip y x).trans ((leg y ya yb yc yx).trans hyz'.symm))
    ((flip z x).trans ((leg z za zb zc zx).trans hyz'.symm))

open Erdos639
open scoped BigOperators
variable {n : ℕ} {C : Sym2 (Fin n) → Fin 2}
private abbrev U (C : Sym2 (Fin n) → Fin 2) (x y : Fin n) :=
  s(x,y) ∈ uncoveredEdges C
private theorem rev {x y : Fin n} (h : U C x y) : U C y x := by
  simpa only [U, Sym2.eq_swap (a := y) (b := x)] using h
private theorem sep {x y : Fin n} (h : U C x y) : x ≠ y := by
  rintro rfl
  exact h.1 (by simp)
private noncomputable def edges (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical exact S.sym2.filter (· ∈ uncoveredEdges C)
private noncomputable def nbr (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical exact S.filter (fun y => U C x y)
@[simp] private theorem mem_edges {x y : Fin n} {S : Finset (Fin n)} :
    s(x,y) ∈ edges C S ↔ (x ∈ S ∧ y ∈ S) ∧ U C x y := by
  classical simp [edges, U]
@[simp] private theorem mem_nbr {x y : Fin n} {S : Finset (Fin n)} :
    y ∈ nbr C S x ↔ y ∈ S ∧ U C x y := by
  classical simp [nbr]
private theorem subset_nbr (x : Fin n) (S : Finset (Fin n)) : nbr C S x ⊆ S :=
  fun _ h => (mem_nbr.mp h).1

private theorem cover_bound (S A : Finset (Fin n)) (k : ℕ)
    (hc : ∀ x ∈ S, ∀ y ∈ S, U C x y → x ∈ A ∨ y ∈ A)
    (hk : ∀ x ∈ A, (nbr C S x).card ≤ k) : (edges C S).card ≤ A.card*k := by
  classical
  let B := fun x : Fin n => (nbr C S x).image (fun y => s(x,y))
  calc
    _ ≤ (A.biUnion B).card := by
      apply Finset.card_le_card
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        obtain ⟨⟨hx,hy⟩,hu⟩ := mem_edges.mp he
        rcases hc x hx y hy hu with h|h
        · exact Finset.mem_biUnion.mpr ⟨x,h,Finset.mem_image.mpr ⟨y,mem_nbr.mpr ⟨hy,hu⟩,rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨y,h,Finset.mem_image.mpr ⟨x,mem_nbr.mpr ⟨hx,rev hu⟩,Sym2.eq_swap⟩⟩
    _ ≤ ∑ x ∈ A, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ A, k := by
      apply Finset.sum_le_sum
      intro x hx
      exact Finset.card_image_le.trans (hk x hx)
    _ = _ := by simp

private def tri (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, U C a b ∧ U C a c ∧ U C b c

private theorem prod_quarter (a b : ℕ) : a*b ≤ (a+b)^2/4 := by
  have hh : (4:ℤ)*(a*b) ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
  have hn : 4*(a*b) ≤ (a+b)^2 := by exact_mod_cast hh
  omega

private theorem triangle_free_bound (S : Finset (Fin n)) (h : ¬tri C S) :
    (edges C S).card ≤ S.card^2/4 := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨v,hv,hmax⟩ := S.exists_max_image (fun x => (nbr C S x).card) hs
    let N := nbr C S v
    have hc : ∀ x ∈ S, ∀ y ∈ S, U C x y → x ∈ S \ N ∨ y ∈ S \ N := by
      intro x hx y hy hu
      by_contra! hn
      have xx : x ∈ N := by simpa [hx] using hn.1
      have yy : y ∈ N := by simpa [hy] using hn.2
      exact h ⟨v,hv,x,hx,y,hy,(mem_nbr.mp xx).2,(mem_nbr.mp yy).2,hu⟩
    have key := cover_bound S (S \ N) N.card hc (fun x hx => hmax x (Finset.mem_sdiff.mp hx).1)
    have hh : (S \ N).card + N.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (subset_nbr v S)
    have hp := prod_quarter (S \ N).card N.card
    rw [hh] at hp
    exact key.trans hp
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    simp [edges]

private abbrev normTri (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, U C a b ∧ U C a c ∧ U C b c ∧
    C s(a,b) = C s(a,c) ∧ C s(a,b) ≠ C s(b,c)
private theorem normalize {S : Finset (Fin n)} (ht : tri C S) : normTri C S := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := ht
  have flip (i j : Fin n) : C s(i,j) = C s(j,i) := congrArg C Sym2.eq_swap
  by_cases h : C s(a,b) = C s(a,c)
  · exact ⟨a,ha,b,hb,c,hc,hab,hac,hbc,h, fun e => blocked hab (sep hac).symm
      (sep hbc).symm h.symm e.symm⟩
  · rcases two_cases _ _ (C s(b,c)) h with e|e
    · exact ⟨b,hb,a,ha,c,hc,rev hab,hbc,hac,(flip b a).trans e.symm,
        fun eq => h ((flip a b).trans eq)⟩
    · exact ⟨c,hc,a,ha,b,hb,rev hac,rev hbc,hab,
        (flip c a).trans (e.symm.trans (flip b c)),fun eq => h (eq.symm.trans (flip c a))⟩

private theorem delete_two {S : Finset (Fin n)} {a b c : Fin n}
    (h : ∀ x ∈ S, U C a x → x = b ∨ x = c) :
    (edges C S).card ≤ (edges C (S.erase a)).card + 2 := by
  classical
  let F : Finset (Sym2 (Fin n)) := {s(a,b),s(a,c)}
  have hs : edges C S ⊆ edges C (S.erase a) ∪ F := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨⟨hx,hy⟩,hu⟩ := mem_edges.mp he
      by_cases ex : x = a
      · subst x
        rcases h y hy hu with rfl|rfl <;> simp [F]
      by_cases ey : y = a
      · subst y
        rcases h x hx (rev hu) with hxb|hxc <;> simp [F, *]
      · exact Finset.mem_union_left _ (mem_edges.mpr
          ⟨⟨Finset.mem_erase.mpr ⟨ex,hx⟩,Finset.mem_erase.mpr ⟨ey,hy⟩⟩,hu⟩)
  have hF : F.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hF _))

private theorem structural {S : Finset (Fin n)} (ht : tri C S) :
    (edges C S).card ≤ 4*S.card ∨
    ∃ a ∈ S, (edges C S).card ≤ (edges C (S.erase a)).card + 2 := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,same,diff⟩ := normalize ht
  by_cases he : ∃ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ U C a x
  · obtain ⟨x,hx,xa,xb,xc,hax⟩ := he
    let A : Finset (Fin n) := {a,b,c,x}
    have cover : ∀ y ∈ S, ∀ z ∈ S, U C y z → y ∈ A ∨ z ∈ A := by
      intro y _ z _ hyz
      by_contra! h
      simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact spoke_forces_star hab hac hbc same diff xa xb xc
        h.1.1 h.1.2.1 h.1.2.2.1 h.2.1 h.2.2.1 h.2.2.2.1 h.1.2.2.2 h.2.2.2.2 hax hyz
    have hA : A.card ≤ 4 := by
      dsimp [A]
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = _ := by simp
    exact Or.inl ((cover_bound S A S.card cover (fun v _ => Finset.card_le_card (subset_nbr v S))).trans
      (Nat.mul_le_mul_right _ hA))
  · right
    refine ⟨a,ha,delete_two (b := b) (c := c) (fun x hx hax => ?_)⟩
    by_contra! h
    exact he ⟨x,hx,(sep hax).symm,h.1,h.2,hax⟩

private theorem growth (m : ℕ) :
    max (4*m) (m^2/4) + 2 ≤ max (4*(m+1)) ((m+1)^2/4) := by
  by_cases h : m < 4
  · interval_cases m <;> decide
  · have hsq : m^2+8 ≤ (m+1)^2 := by nlinarith
    omega

private theorem all_subsets (S : Finset (Fin n)) :
    (edges C S).card ≤ max (4*S.card) (S.card^2/4) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : tri C S
    · rcases structural ht with h|⟨a,ha,h⟩
      · exact h.trans (le_max_left ..)
      · have hsub := ih (S.erase a) (Finset.erase_ssubset ha)
        have hc := Finset.card_erase_add_one ha
        have hg := growth (S.erase a).card
        rw [hc] at hg
        omega
    · exact (triangle_free_bound S ht).trans (le_max_right ..)

theorem result : type_of% @Erdos639.erdos_639 := by
  classical
  apply Filter.eventually_atTop.2
  refine ⟨16, fun n hn C => ?_⟩
  change (uncoveredEdges C).ncard ≤ n^2/4
  have hh := all_subsets (C := C) (Finset.univ : Finset (Fin n))
  have eq : (↑(edges C Finset.univ) : Set (Sym2 (Fin n))) = uncoveredEdges C := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp [U]
  rw [← eq, Set.ncard_coe_finset]
  simp only [Finset.card_univ, Fintype.card_fin] at hh
  have sq : 4*n*4 ≤ n^2 := by nlinarith [Nat.mul_le_mul_right n hn]
  omega
end Submission