import FormalConjectures.ErdosProblems.«1098»

namespace NoncommutingCosets
open Erdos1098
variable {G : Type*} [Group G]

theorem commute_difference {g x y : G} (h : Commute x y)
    (h' : Commute (g * x) (g * y)) : Commute (x⁻¹ * y) g := by
  have e : x * g * y = y * g * x := by
    apply mul_left_cancel (a := g)
    simpa only [Commute, SemiconjBy, mul_assoc] using h'
  change (x⁻¹ * y) * g = g * (x⁻¹ * y)
  calc
    (x⁻¹ * y) * g = x⁻¹ * (y * g * x) * x⁻¹ := by group
    _ = x⁻¹ * (x * g * y) * x⁻¹ := by rw [e]
    _ = g * (y * x⁻¹) := by group
    _ = g * (x⁻¹ * y) := by rw [h.inv_left.eq]

theorem finite_commuting_transversal
    (hf : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (g : G) (s : Set G) (hc : ∀ x ∈ s, ∀ y ∈ s, Commute x y)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬Commute (x⁻¹ * y) g) : s.Finite := by
  have hcl : (nonCommutingGraph G).IsClique ((fun x => g * x) '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hcomm
    exact hd x hx y hy (fun h => hne (congrArg (g * ·) h))
      (commute_difference (hc x hx y hy) hcomm)
  exact (hf _ hcl).of_finite_image (fun _ _ _ _ h => mul_left_cancel h)

end NoncommutingCosets

namespace NcRamsey
variable {I : Type*} {G : Type*} [Group G]
open Erdos1098

theorem finite_two_reps (hf : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (a b : I → G) (ha : Function.Injective a) (hb : Function.Injective b)
    (cover : ∀ i j : I, i ≠ j → ¬ Commute (a i) (a j) ∨ ¬ Commute (b i) (b j)) :
    Finite I := by
  classical
  by_contra hn
  haveI : Infinite I := by first | exact not_finite_iff_infinite.mp hn | exact ⟨hn⟩
  let D := {s : Set I // s.Infinite}
  have step (s : D) : ∃ i ∈ s.1, ∃ t : D, t.1 ⊆ s.1 ∧ i ∉ t.1 ∧
      ((∀ j ∈ t.1, ¬ Commute (a i) (a j)) ∨ (∀ j ∈ t.1, ¬ Commute (b i) (b j))) := by
    obtain ⟨i,hi⟩ := s.2.nonempty
    let A : Set I := {j ∈ s.1 | ¬ Commute (a i) (a j)}
    let B : Set I := {j ∈ s.1 | ¬ Commute (b i) (b j)}
    have sub : s.1 ⊆ insert i (A ∪ B) := by
      intro j hj
      by_cases h : i = j
      · exact Set.mem_insert_iff.mpr (Or.inl h.symm)
      · rcases cover i j h with h | h
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨hj,h⟩)
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨hj,h⟩)
    refine ⟨i,hi,?_⟩
    by_cases hA : A.Infinite
    · exact ⟨⟨A,hA⟩,fun _ h => h.1,fun h => h.2 (Commute.refl _),Or.inl (fun _ h => h.2)⟩
    · have hB : B.Infinite := by
        intro h
        exact s.2 ((((not_not.mp hA : A.Finite)).union h).insert i |>.subset sub)
      exact ⟨⟨B,hB⟩,fun _ h => h.1,fun h => h.2 (Commute.refl _),Or.inr (fun _ h => h.2)⟩
  choose x hx shrink hsub hnot hrel using step
  let seq : ℕ → D := Nat.rec ⟨Set.univ,Set.infinite_univ⟩ (fun _ s => shrink s)
  let idx (n : ℕ) := x (seq n)
  have anti : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le (fun n => hsub (seq n))
  have later {m n : ℕ} (h : m < n) : idx n ∈ (shrink (seq m)).1 :=
    anti (Nat.succ_le_of_lt h) (hx (seq n))
  have ni : Function.Injective idx := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (hnot (seq m) (by change idx m ∈ _; rw [he]; exact later h))
    · exact h
    · exact False.elim (hnot (seq n) (by change idx n ∈ _; rw [← he]; exact later h))
  have small (z : I → G) (hz : Function.Injective z) (w : Set ℕ)
      (hh : ∀ m ∈ w, ∀ n, m < n → ¬ Commute (z (idx m)) (z (idx n))) : w.Finite := by
    refine Set.Finite.of_finite_image (f := fun n => z (idx n)) ?_ (hz.comp ni).injOn
    apply hf
    rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩ hd
    rcases lt_trichotomy m n with h | rfl | h
    · exact hh m hm n h
    · exact (hd rfl).elim
    · exact fun hc => hh n hn m h (Commute.symm hc)
  let W : Set ℕ := {m | ∀ j ∈ (shrink (seq m)).1, ¬ Commute (a (idx m)) (a j)}
  have hW : W.Finite := small a ha W (fun _ hm _ h => hm _ (later h))
  have hV : (Wᶜ).Finite := by
    apply small b hb
    intro m hm n h
    exact ((hrel (seq m)).resolve_left hm) _ (later h)
  exact Set.infinite_univ (α := ℕ) (by simpa using hW.union hV)

end NcRamsey

namespace NoncommutingCosets
open Erdos1098
variable {G : Type*} [Group G]
theorem centralizer_finiteIndex
    (hf : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (g : G) : (Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  classical
  let H := Subgroup.centralizer ({g} : Set G)
  let I := G ⧸ H
  let a (i : I) : G := Quotient.out i
  have ar (i : I) : (QuotientGroup.mk (a i) : I) = i := Quotient.out_eq i
  have ai : Function.Injective a := fun i j h =>
    (ar i).symm.trans ((congrArg (fun x : G => (QuotientGroup.mk x : I)) h).trans (ar j))
  haveI : Finite I := NcRamsey.finite_two_reps hf a (fun i => g*a i) ai
    (fun _ _ h => ai (mul_left_cancel h)) (by
      intro i j hij
      by_cases h : Commute (a i) (a j)
      · right
        intro hc
        have hd := commute_difference h hc
        have hh : (a i)⁻¹*a j ∈ H := Subgroup.mem_centralizer_iff.mpr (by
          intro z hz
          obtain rfl := Set.mem_singleton_iff.mp hz
          exact hd.eq.symm)
        exact hij ((ar i).symm.trans ((QuotientGroup.eq.mpr hh).trans (ar j)))
      · exact Or.inl h)
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (inferInstance : Finite I)
end NoncommutingCosets


namespace NcSplit
open Erdos1098
variable {G : Type*} [Group G]

private abbrev State (G : Type*) [Group G] :=
  {p : Finset G × G // ∀ z ∈ p.1, ¬ Commute z p.2}

private theorem keep {a t x : G} (ht : ¬Commute a t) (hx : Commute a x) :
    ¬Commute a (t*x) := by
  intro h
  apply ht
  change a*t=t*a
  apply mul_right_cancel (b := x)
  calc
    a*t*x = a*(t*x) := mul_assoc _ _ _
    _ = (t*x)*a := h.eq
    _ = t*a*x := by rw [mul_assoc, ← hx.eq, ← mul_assoc]

private theorem split {t x y : G} (htx : Commute t x) (hty : Commute t y)
    (hxy : ¬Commute x y) : ¬Commute (t*x) (t*y) := by
  intro h
  apply hxy
  change x*y=y*x
  apply mul_left_cancel (a := t*t)
  calc
    t*t*(x*y) = (t*x)*(t*y) := by simp only [mul_assoc]; rw [← mul_assoc t x y, htx.eq, mul_assoc]
    _ = (t*y)*(t*x) := h.eq
    _ = t*t*(y*x) := by simp only [mul_assoc]; rw [← mul_assoc y t x, ← hty.eq, mul_assoc]

theorem abelian_centralizer
    (hf : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ S : Finset G, ∀ x y : G, (∀ z ∈ S, Commute z x) →
      (∀ z ∈ S, Commute z y) → Commute x y := by
  classical
  by_contra! bad
  have extend (p : State G) : ∃ u v : G,
      (∀ z ∈ p.val.1, ¬Commute z u) ∧
      (∀ z ∈ p.val.1, ¬Commute z v) ∧ ¬Commute u v := by
    obtain ⟨x,y,hx,hy,hxy⟩ := bad (insert p.val.2 p.val.1)
    refine ⟨p.val.2*x,p.val.2*y,?_,?_,?_⟩
    · exact fun z hz => keep (p.property z hz) (hx z (Finset.mem_insert_of_mem hz))
    · exact fun z hz => keep (p.property z hz) (hy z (Finset.mem_insert_of_mem hz))
    · exact split (hx _ (Finset.mem_insert_self _ _)) (hy _ (Finset.mem_insert_self _ _)) hxy
  choose u v hu hv huv using extend
  let step (p : State G) : State G := ⟨(insert (u p) p.val.1,v p), by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact huv p
    · exact hv p z h⟩
  let f : ℕ → State G := Nat.rec ⟨(∅,1),by simp⟩ (fun _ p => step p)
  have hstep (n : ℕ) : (f (n+1)).val.1 = insert (u (f n)) (f n).val.1 := rfl
  have hm : Monotone (fun n => (f n).val.1) := monotone_nat_of_le_succ
    (fun n => by change (f n).val.1 ⊆ (f (n+1)).val.1; rw [hstep]; exact Finset.subset_insert _ _)
  let a (n : ℕ) := u (f n)
  have apart (m n : ℕ) (hmn : m < n) : ¬Commute (a m) (a n) := by
    apply hu (f n)
    apply hm (Nat.succ_le_of_lt hmn)
    change u (f m) ∈ insert (u (f m)) (f m).val.1
    exact Finset.mem_insert_self _ _
  have rel (m n : ℕ) (hmn : m ≠ n) : ¬Commute (a m) (a n) := by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact apart m n h
    · exact fun hc => apart n m h hc.symm
  have hi : Function.Injective a := by
    intro m n h
    by_contra hne
    exact rel m n hne (h ▸ Commute.refl _)
  have hc : (nonCommutingGraph G).IsClique (Set.range a) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact rel i j (fun h => hne (congrArg a h))
  exact (Set.infinite_range_of_injective hi) (hf _ hc)

end NcSplit


namespace NcFinish
open Erdos1098
variable {G : Type*} [Group G]

theorem centerIndex
    (hsing : ∀ g : G, (Subgroup.centralizer ({g} : Set G)).FiniteIndex)
    (hab : ∃ S : Finset G, ∀ x y : G, (∀ z ∈ S, Commute z x) →
      (∀ z ∈ S, Commute z y) → Commute x y) : (Subgroup.center G).FiniteIndex := by
  classical
  have fin (s : Finset G) : (Subgroup.centralizer (s : Set G)).FiniteIndex := by
    induction s using Finset.induction_on with
    | empty =>
      apply Subgroup.finiteIndex_of_le (H := (⊤ : Subgroup G))
      intro x _
      exact Subgroup.mem_centralizer_iff.mpr (by simp)
    | @insert a s ha ih =>
      haveI := hsing a
      haveI := ih
      apply Subgroup.finiteIndex_of_le (H := Subgroup.centralizer ({a} : Set G) ⊓
        Subgroup.centralizer (s : Set G))
      intro x hx
      apply Subgroup.mem_centralizer_iff.mpr
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Subgroup.mem_centralizer_iff.mp hx.1 _ (Set.mem_singleton _)
      · exact Subgroup.mem_centralizer_iff.mp hx.2 z hz
  obtain ⟨S,hab⟩ := hab
  let H := Subgroup.centralizer (S : Set G)
  haveI : H.FiniteIndex := fin S
  let Q := G ⧸ H
  haveI : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let r (q : Q) : G := Quotient.out q
  let T := S ∪ (Set.finite_range r).toFinset
  haveI : (Subgroup.centralizer (T : Set G)).FiniteIndex := fin T
  have hle : Subgroup.centralizer (T : Set G) ≤ Subgroup.center G := by
    intro x hx
    have hx' := Subgroup.mem_centralizer_iff.mp hx
    have hxS (z) (hz : z ∈ S) : Commute z x := hx' _ (Finset.mem_union_left _ hz)
    apply Subgroup.mem_center_iff.mpr
    intro g
    let q : Q := QuotientGroup.mk g
    have hr : Commute (r q) x := hx' _ (Finset.mem_union_right _ (by simp [Set.Finite.mem_toFinset]))
    have eqcos : (QuotientGroup.mk (r q) : G ⧸ H) = QuotientGroup.mk g := Quotient.out_eq q
    have hh := Subgroup.mem_centralizer_iff.mp (QuotientGroup.eq.mp eqcos)
    have hprod := hr.mul_left (hab _ _ (fun z hz => hh z hz) hxS)
    simpa [mul_assoc] using hprod.eq
  exact Subgroup.finiteIndex_of_le hle

end NcFinish

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  classical
  intro G _ hf
  haveI : (Subgroup.center G).FiniteIndex :=
    NcFinish.centerIndex (NoncommutingCosets.centralizer_finiteIndex hf) (NcSplit.abelian_centralizer hf)
  let Q := G ⧸ Subgroup.center G
  haveI : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite Q
  refine ⟨Fintype.card Q, ?_⟩
  intro s hs
  have hinj : Set.InjOn (fun g : G => (QuotientGroup.mk g : Q)) s := by
    intro x hx y hy hxy
    by_contra hne
    apply hs hx hy hne
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center G, y = x * z :=
      ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy, by group⟩
    rw [mul_assoc, Subgroup.mem_center_iff.mp hz x, ← mul_assoc]
  simpa using Finset.card_le_card_of_injOn _ (t := Finset.univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj