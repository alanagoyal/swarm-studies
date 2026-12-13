import FormalConjectures.ErdosProblems.«639»
/-! An independent degree and vertex-cover proof of the eventual bound. -/

open Sym2
open scoped BigOperators
namespace Submission
variable {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
private theorem block {x y z : Fin n} (h : s(x,y) ∈ Erdos639.uncoveredEdges C)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : C s(x,z) = C s(x,y)) (hy : C s(y,z) = C s(x,y)) : False :=
  h.2 x y rfl ⟨z, hzx, hzy, hx, hy⟩
private theorem two (x y z : Fin 2) (h : x ≠ z) (h' : y ≠ z) : x = y := by decide +revert

theorem apex {a b c : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    {w : Fin n} (wa : w ≠ a) (wb : w ≠ b) (wc : w ≠ c) :
    C s(a,w) = C s(b,c) := by
  by_contra h
  have hw := two _ _ _ h diff
  have nb : C s(b,w) ≠ C s(a,b) := fun e => block C hab wa wb hw e
  have nc : C s(c,w) ≠ C s(a,b) := fun e => block C hac wa wc (hw.trans same) (e.trans same)
  exact block C hbc wb wc (two _ _ _ nb (Ne.symm diff)) (two _ _ _ nc (Ne.symm diff))

theorem exterior {a b c u v : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c)
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c)
    (huv : s(u,v) ∈ Erdos639.uncoveredEdges C) :
    C s(u,v) = C s(a,b) ∧ C s(b,u) ≠ C s(b,v) := by
  have au := apex C hab hac hbc same diff ua ub uc
  have av := apex C hab hac hbc same diff va vb vc
  have pair (i j : Fin n) : C s(i,j) = C s(j,i) := congrArg C (by apply Sym2.eq_swap)
  have red : C s(u,v) = C s(a,b) := by
    by_contra h
    have blue := two _ _ _ h (Ne.symm diff)
    exact block C huv ua.symm va.symm ((pair u a).trans (au.trans blue.symm))
      ((pair v a).trans (av.trans blue.symm))
  refine ⟨red, ?_⟩
  intro eql
  by_cases hr : C s(b,u) = C s(a,b)
  · exact block C huv ub.symm vb.symm ((pair u b).trans (hr.trans red.symm))
      ((pair v b).trans (eql.symm.trans (hr.trans red.symm)))
  · have bu := two _ _ _ hr (Ne.symm diff)
    have bv := eql.symm.trans bu
    have cu : C s(c,u) ≠ C s(b,c) := fun h => block C hbc ub uc bu h
    have cv : C s(c,v) ≠ C s(b,c) := fun h => block C hbc vb vc bv h
    exact block C huv uc.symm vc.symm ((pair u c).trans ((two _ _ _ cu diff).trans red.symm))
      ((pair v c).trans ((two _ _ _ cv diff).trans red.symm))

theorem four_cover {a b c w : Fin n}
    (hab : s(a,b) ∈ Erdos639.uncoveredEdges C)
    (hac : s(a,c) ∈ Erdos639.uncoveredEdges C)
    (hbc : s(b,c) ∈ Erdos639.uncoveredEdges C)
    (same : C s(a,b) = C s(a,c)) (diff : C s(a,b) ≠ C s(b,c))
    (wa : w ≠ a) (wb : w ≠ b) (wc : w ≠ c)
    (haw : s(a,w) ∈ Erdos639.uncoveredEdges C)
    {u v : Fin n} (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (uw : u ≠ w)
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) (vw : v ≠ w) :
    s(u,v) ∉ Erdos639.uncoveredEdges C := by
  intro huv
  have aw := apex C hab hac hbc same diff wa wb wc
  have red := (exterior C hab hac hbc same diff ua ub uc va vb vc huv).1
  have forced (z : Fin n) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) (zw : z ≠ w) :
      C s(w,z) = C s(a,b) := by
    have az := apex C hab hac hbc same diff za zb zc
    refine two _ _ _ ?_ diff
    intro hz
    exact block C haw za zw (az.trans aw.symm) (hz.trans aw.symm)
  have rev (i j : Fin n) : C s(i,j) = C s(j,i) := congrArg C (by apply Sym2.eq_swap)
  exact block C huv uw.symm vw.symm
    ((rev u w).trans ((forced u ua ub uc uw).trans red.symm))
    ((rev v w).trans ((forced v va vb vc vw).trans red.symm))

private noncomputable def stars {V : Type*} [DecidableEq V]
    (S : Finset V) (N : V → Finset V) : Finset (Sym2 V) :=
  S.biUnion fun i => (N i).image fun j => s(i,j)

private theorem star_bound {V : Type*} [DecidableEq V] (S : Finset V)
    (N : V → Finset V) (k : ℕ) (h : ∀ i ∈ S, (N i).card ≤ k) :
    (stars S N).card ≤ S.card * k := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ((N i).image fun j => s(i,j)).card := by
      unfold stars
      apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, k := Finset.sum_le_sum fun i hi => Finset.card_image_le.trans (h i hi)
    _ = _ := by simp

private theorem in_star {V : Type*} [DecidableEq V] {S : Finset V}
    {N : V → Finset V} {i j : V} (hi : i ∈ S) (hj : j ∈ N i) :
    s(i,j) ∈ stars S N := by
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩

private theorem count_cover (F : Finset (Sym2 (Fin n)))
    (h : ∀ i j, s(i,j) ∈ Erdos639.uncoveredEdges C → s(i,j) ∈ F) :
    (Erdos639.uncoveredEdges C).ncard ≤ F.card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard
  intro e
  induction e using Sym2.inductionOn with
  | _ i j => exact h i j
  all_goals exact Set.toFinite _

private theorem numeric (n l b d : ℕ) (hn : 8 ≤ n) (hs : l + b + d = n) :
    l * 2 + b*d ≤ n^2/4 := by
  suffices h : 4*(l*2+b*d) ≤ n^2 by omega
  zify at *
  have hprod := mul_nonneg (show (0:ℤ) ≤ l by positivity)
    (show (0:ℤ) ≤ n + b + d - 8 by omega)
  have he := congrArg (fun x : ℤ => x * ((n:ℤ) + b + d)) hs
  nlinarith only [hprod, he, sq_nonneg ((b:ℤ)-d)]

theorem result : type_of% @Erdos639.erdos_639 := by
  classical
  apply Filter.eventually_atTop.2
  refine ⟨16, ?_⟩
  intro n hn C
  change (Erdos639.uncoveredEdges C).ncard ≤ n^2 / 4
  let A (i j : Fin n) := s(i,j) ∈ Erdos639.uncoveredEdges C
  have sw (i j : Fin n) : s(i,j) = s(j,i) := by apply Sym2.eq_swap
  have sym {i j : Fin n} (h : A i j) : A j i := by
    change s(j,i) ∈ _
    rw [sw j i]
    exact h
  have irr (i : Fin n) : ¬ A i i := fun h => h.1 (by simp)
  have neq {i j : Fin n} (h : A i j) : i ≠ j := by
    rintro rfl
    exact irr _ h
  by_cases cover : ∃ S : Finset (Fin n), S.card ≤ 4 ∧
      ∀ i j, A i j → i ∈ S ∨ j ∈ S
  · obtain ⟨S, hS, hh⟩ := cover
    let whole := fun _ : Fin n => (Finset.univ : Finset (Fin n))
    have hcount := count_cover C (stars S whole) (by
      intro i j e
      rcases hh i j e with hi | hj
      · exact in_star hi (Finset.mem_univ j)
      · rw [sw i j]
        exact in_star hj (Finset.mem_univ i))
    have hstar := star_bound S whole n (by simp [whole])
    have hmul := Nat.mul_le_mul_right n hS
    have hquad : 16*n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hn
    omega
  let U (i : Fin n) := Finset.univ.filter (A i)
  have memU {i j : Fin n} : j ∈ U i ↔ A i j := by simp [U]
  let H := Finset.univ.filter fun i : Fin n => 2 < (U i).card
  have memH {i : Fin n} : i ∈ H ↔ 2 < (U i).card := by simp [H]
  have tip {a b c : Fin n} (hab : A a b) (hac : A a c) (hbc : A b c)
      (same : C s(a,b) = C s(a,c)) : a ∉ H := by
    have diff : C s(a,b) ≠ C s(b,c) := by
      intro eq
      exact block C hab (neq hac).symm (neq hbc).symm same.symm eq.symm
    have sub : U a ⊆ {b,c} := by
      intro w hw
      by_contra no
      have wb : w ≠ b := fun e => no (by simp [e])
      have wc : w ≠ c := fun e => no (by simp [e])
      have haw := memU.mp hw
      have wa := (neq haw).symm
      apply cover
      refine ⟨{a,b,c,w}, ?_, ?_⟩
      · have h0 := Finset.card_insert_le a ({b,c,w} : Finset (Fin n))
        have h1 := Finset.card_insert_le b ({c,w} : Finset (Fin n))
        have h2 := Finset.card_insert_le c ({w} : Finset (Fin n))
        simp only [Finset.card_singleton] at h2
        omega
      · intro i j hij
        by_contra nope
        have hno : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ w := by
          simpa using (show i ∉ ({a,b,c,w} : Finset (Fin n)) from fun h => nope (Or.inl h))
        have hno' : j ≠ a ∧ j ≠ b ∧ j ≠ c ∧ j ≠ w := by
          simpa using (show j ∉ ({a,b,c,w} : Finset (Fin n)) from fun h => nope (Or.inr h))
        exact four_cover C hab hac hbc same diff wa wb wc haw
          hno.1 hno.2.1 hno.2.2.1 hno.2.2.2 hno'.1 hno'.2.1 hno'.2.2.1 hno'.2.2.2 hij
    intro high
    have h1 := Finset.card_le_card sub
    have h2 := Finset.card_insert_le b ({c} : Finset (Fin n))
    simp only [Finset.card_singleton] at h2
    have := memH.mp high
    omega
  have triangle {i j k : Fin n} (hi : i ∈ H) (hj : j ∈ H) (hk : k ∈ H)
      (ij : A i j) (ik : A i k) (jk : A j k) : False := by
    by_cases h : C s(i,j) = C s(i,k)
    · exact tip ij ik jk h hi
    by_cases h' : C s(i,j) = C s(j,k)
    · exact tip (sym ij) jk ik (by simpa only [sw j i] using h') hj
    have e := two _ _ _ (Ne.symm h) (Ne.symm h')
    exact tip (sym ik) (sym jk) ij (by simpa only [sw k i, sw k j] using e) hk
  let N (i : Fin n) := if i ∈ H then H.filter (A i) else ∅
  have mn {i j : Fin n} : j ∈ N i ↔ i ∈ H ∧ j ∈ H ∧ A i j := by
    by_cases h : i ∈ H <;> simp [N,h]
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v, hv, maxv⟩ := Finset.exists_max_image Finset.univ (fun i => (N i).card) nonempty
  let B := H \ N v
  let L := Finset.univ \ H
  have subN : N v ⊆ H := fun i hi => (mn.mp hi).2.1
  have sB : B.card + (N v).card = H.card := by
    exact Finset.card_sdiff_add_card_eq_card subN
  have sL : L.card + H.card = n := by
    simpa [L] using (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H))
  have hcount := count_cover C (stars L U ∪ stars B N) (by
    intro i j hij
    by_cases hi : i ∈ H
    · by_cases hj : j ∈ H
      · apply Finset.mem_union_right
        by_cases vi : i ∈ N v
        · have vj : j ∉ N v := by
            intro t
            exact triangle (mn.mp vi).1 hi hj (mn.mp vi).2.2 (mn.mp t).2.2 hij
          rw [sw i j]
          exact in_star (Finset.mem_sdiff.mpr ⟨hj, vj⟩) (mn.mpr ⟨hj,hi,sym hij⟩)
        · exact in_star (Finset.mem_sdiff.mpr ⟨hi, vi⟩) (mn.mpr ⟨hi,hj,hij⟩)
      · apply Finset.mem_union_left
        rw [sw i j]
        exact in_star (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩) (memU.mpr (sym hij))
    · exact Finset.mem_union_left _ (in_star
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩) (memU.mpr hij)))
  calc
    _ ≤ _ := hcount
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ L.card*2 + B.card*(N v).card := Nat.add_le_add
      (star_bound L U 2 fun i hi => Nat.le_of_not_gt (fun e =>
        (Finset.mem_sdiff.mp hi).2 (memH.mpr e)))
      (star_bound B N _ fun i _ => maxv i (Finset.mem_univ i))
    _ ≤ _ := numeric n L.card B.card (N v).card (by omega) (by omega)

end Submission