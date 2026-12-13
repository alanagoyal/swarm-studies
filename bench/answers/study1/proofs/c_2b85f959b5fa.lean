import FormalConjectures.ErdosProblems.«1098»
/-! A direct proof using minimal subsets under common-neighborhood restriction. -/
open Set
namespace Birch
variable {G : Type*} [Group G]

private def Below (T S : Set G) : Prop :=
  T ⊆ S ∧ ∃ x ∈ S, ∀ y ∈ T, x * y ≠ y * x

private theorem minimal
    (hf : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (P : Set G → Prop) (ex : ∃ s, P s) :
    ∃ s, P s ∧ ∀ t, Below t s → ¬P t := by
  classical
  by_contra! bad
  let D := {s : Set G // P s}
  have step (d : D) : ∃ e : D, Below e.val d.val := by
    obtain ⟨t, hb, ht⟩ := bad d.val d.property
    exact ⟨⟨t, ht⟩, hb⟩
  let f : ℕ → D := Nat.rec ⟨ex.choose, ex.choose_spec⟩ (fun _ d => (step d).choose)
  have hstep (n : ℕ) : Below (f (n+1)).val (f n).val := (step (f n)).choose_spec
  have sub : Antitone (fun n => (f n).val) := antitone_nat_of_succ_le (fun n => (hstep n).1)
  choose x hx hn using (fun n => (hstep n).2)
  have edges {i j : ℕ} (h : i < j) : x i * x j ≠ x j * x i :=
    hn i _ (sub (show i+1 ≤ j from h) (hx j))
  have hi : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (edges h (by rw [hij]))
    · exact h
    · exact False.elim (edges h (by rw [hij]))
  apply (Set.infinite_range_of_injective hi)
  apply hf
  intro a ha b hb hab
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rcases lt_trichotomy i j with h|h|h
  · exact edges h
  · exact (hab (congrArg x h)).elim
  · exact (edges h).symm

private def Bdd (S : Set G) : Prop := ∃ n : ℕ, ∀ s : Finset G,
  (s : Set G) ⊆ S → (Erdos1098.nonCommutingGraph G).IsClique (s : Set G) → s.card ≤ n

private theorem bmono {S T : Set G} (h : S ⊆ T) (ht : Bdd T) : Bdd S := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, fun s hs => hn s (hs.trans h)⟩

private theorem bunion {S T : Set G} (hs : Bdd S) (ht : Bdd T) : Bdd (S ∪ T) := by
  classical
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  refine ⟨n+m, fun s hst hc => ?_⟩
  have h1 := hn (s.filter (· ∈ S)) (by intro x hx; exact (Finset.mem_filter.mp hx).2)
    (by intro a ha b hb hne; exact hc (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne)
  have h2 := hm (s.filter (· ∉ S)) (by
    intro x hx
    obtain ⟨hu, hv⟩ := Finset.mem_filter.mp hx
    exact Or.resolve_left (hst hu) hv)
    (by intro a ha b hb hne; exact hc (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hne)
  have h3 := Finset.card_filter_add_card_filter_not (s := s) (fun x => x ∈ S)
  omega

private theorem pair {S : Set G} (hs : ¬ Bdd S) :
    ∃ x ∈ S, ∃ y ∈ S, x*y ≠ y*x := by
  by_contra! h
  apply hs
  refine ⟨1, fun s hsub hc => Finset.card_le_one.mpr ?_⟩
  intro x hx y hy
  by_contra hne
  exact hc hx hy hne (h x (hsub hx) y (hsub hy))

private def cos (p : G) (H : Set G) := (fun h => p*h) '' H

private theorem strip {p x y k : G} (hx : Commute x p) (hz : Commute (y*k) p)
    (hk : Commute k x) (hn : x*y ≠ y*x) :
    (p*x)*(p*(y*k)) ≠ (p*(y*k))*(p*x) := by
  intro he
  simp only [mul_assoc, hx.left_comm, hz.left_comm, mul_left_cancel_iff] at he
  apply hn
  apply mul_right_cancel (b := k)
  calc
    (x*y)*k = x*(y*k) := mul_assoc _ _ _
    _ = (y*k)*x := by simpa only [mul_assoc] using he
    _ = (y*x)*k := by rw [mul_assoc, hk.eq, mul_assoc]

private theorem solve
    (hf : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    Bdd (Set.univ : Set G) := by
  classical
  by_contra h
  obtain ⟨A, hA, hmin⟩ := minimal hf (fun s => ¬ Bdd s) ⟨_, h⟩
  let N (x : G) : Set G := {y ∈ A | x*y ≠ y*x}
  have small (x : G) (hx : x ∈ A) : Bdd (N x) := by
    apply Classical.byContradiction
    exact hmin (N x) ⟨fun _ hy => hy.1, x, hx, fun _ hy => hy.2⟩
  let Good (S : Set G) : Prop := ∃ (p : G) (H : Set G), S = cos p H ∧
    (∀ u ∈ H, ∀ v ∈ H, u*v ∈ H) ∧ (∀ u ∈ H, Commute u p) ∧ ¬ Bdd (A ∩ H)
  have ex : ∃ S, Good S := by
    refine ⟨_, 1, Set.univ, rfl, fun _ _ _ _ => Set.mem_univ _, fun u _ => Commute.one_right u, ?_⟩
    simpa using hA
  obtain ⟨S, ⟨p,H,rfl,closed,cp,big⟩, mincos⟩ := minimal hf Good ex
  obtain ⟨x, hx, y, hy, hxy⟩ := pair big
  let K : Set G := {k ∈ H | Commute k x ∧ Commute k y}
  have stillbig : ¬ Bdd (A ∩ K) := by
    intro bk
    apply big
    apply bmono (T := (A ∩ K) ∪ (N x ∪ N y)) _ (bunion bk (bunion (small x hx.1) (small y hy.1)))
    intro k hk
    by_cases h1 : x*k = k*x
    · by_cases h2 : y*k = k*y
      · exact Or.inl ⟨hk.1, hk.2, h1.symm, h2.symm⟩
      · exact Or.inr (Or.inr ⟨hk.1,h2⟩)
    · exact Or.inr (Or.inl ⟨hk.1,h1⟩)
  apply mincos (cos (p*y) K)
  · constructor
    · rintro _ ⟨k,hk,rfl⟩
      exact ⟨y*k, closed y hy.2 k hk.1, (mul_assoc _ _ _).symm⟩
    · refine ⟨p*x, ⟨x,hx.2,rfl⟩, ?_⟩
      rintro _ ⟨k,hk,rfl⟩
      change (p*x)*((p*y)*k) ≠ ((p*y)*k)*(p*x)
      rw [mul_assoc p y k]
      exact strip (cp x hx.2) (cp _ (closed y hy.2 k hk.1)) hk.2.1 hxy
  · refine ⟨p*y, K, rfl, ?_, ?_, stillbig⟩
    · intro u hu v hv
      exact ⟨closed u hu.1 v hv.1, hu.2.1.mul_left hv.2.1, hu.2.2.mul_left hv.2.2⟩
    · intro u hu
      exact (cp u hu.1).mul_right hu.2.2

end Birch

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  intro G _ hf
  obtain ⟨n, hn⟩ := Birch.solve hf
  exact ⟨n, fun s => hn s (Set.subset_univ _)⟩
