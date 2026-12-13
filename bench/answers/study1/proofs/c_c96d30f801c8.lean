import FormalConjectures.ErdosProblems.«1098»

/-! A direct proof using conjugation fibers. -/

namespace Submission
variable {G : Type*} [Group G]

theorem coset_commute_iff {g a b : G} (hab : Commute a b) :
    Commute (g * a) (g * b) ↔ a * g * a⁻¹ = b * g * b⁻¹ := by
  change g * a * (g * b) = g * b * (g * a) ↔ _
  rw [mul_assoc, mul_assoc, mul_left_cancel_iff]
  constructor
  · intro h
    calc
      a * g * a⁻¹ = (a * (g * b)) * (b⁻¹ * a⁻¹) := by group
      _ = (b * (g * a)) * (a⁻¹ * b⁻¹) := by rw [h, hab.inv_inv.eq]
      _ = b * g * b⁻¹ := by group
  · intro h
    calc
      a * (g * b) = (a * g * a⁻¹) * (a * b) := by group
      _ = (b * g * b⁻¹) * (b * a) := by rw [h, hab.eq]
      _ = b * (g * a) := by group
theorem finite_conjugates_of_commuting_family
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    {ι : Type*} (a : ι → G) (ha : ∀ i j, Commute (a i) (a j)) (g : G) :
    (Set.range fun i => a i * g * (a i)⁻¹).Finite := by
  classical
  let c := fun i => a i * g * (a i)⁻¹
  let pick (x : Set.range c) : ι := x.property.choose
  have hp (x : Set.range c) : c (pick x) = x.val := x.property.choose_spec
  let u (x : Set.range c) : G := g * a (pick x)
  have classify (x y : Set.range c) : Commute (u x) (u y) → x = y := by
    intro hc
    apply Subtype.ext
    rw [← hp x, ← hp y]
    exact (coset_commute_iff (ha (pick x) (pick y))).1 hc
  have clique : (Erdos1098.nonCommutingGraph G).IsClique (Set.range u) := by
    intro v ⟨x, hx⟩ w ⟨y, hy⟩ hvw
    subst v
    subst w
    intro heq
    exact hvw (congrArg u (classify x y heq))
  haveI : Finite (Set.range u) := (h _ clique).to_subtype
  haveI : Finite (Set.range c) := Finite.of_injective
    (fun x : Set.range c => (⟨u x, x, rfl⟩ : Set.range u)) (by
      intro x y heq
      apply classify
      have hv : u x = u y := congrArg Subtype.val heq
      rw [hv])
  exact Set.toFinite (Set.range c)


/-- A finite cover by translates of an abelian set suffices. -/
theorem bounded_of_finite_translate_cover
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    {ι κ : Type*} [Finite ι] (r : ι → G) (a : κ → G)
    (ha : ∀ i j, Commute (a i) (a j))
    (cover : ∀ x : G, ∃ i j, x = r i * a j) :
    ∃ n : ℕ, ∀ s : Finset G, (Erdos1098.nonCommutingGraph G).IsClique (s : Set G) →
      s.card ≤ n := by
  classical
  let c (i : ι) (j : κ) := a j * r i * (a j)⁻¹
  let C (i : ι) := Set.range (c i)
  haveI (i : ι) : Finite (C i) :=
    (finite_conjugates_of_commuting_family h a ha (r i)).to_subtype
  let i (x : G) := (cover x).choose
  let j (x : G) := (cover x).choose_spec.choose
  have repr (x : G) : x = r (i x) * a (j x) := (cover x).choose_spec.choose_spec
  let color (x : G) : Σ t, C t := ⟨i x, ⟨c (i x) (j x), j x, rfl⟩⟩
  have same (x y : G) (e : color x = color y) : Commute x y := by
    have hi : i x = i y := congrArg Sigma.fst e
    have hc : c (i x) (j x) = c (i y) (j y) :=
      congrArg (fun z : Σ t, C t => (z.2 : G)) e
    rw [hi] at hc
    have hr : Commute (r (i x) * a (j x)) (r (i y) * a (j y)) := by
      rw [hi]
      exact (coset_commute_iff (ha _ _)).2 hc
    exact (congrArg₂ (fun p q : G => Commute p q) (repr x) (repr y)).mpr hr
  letI := Fintype.ofFinite (Σ t, C t)
  refine ⟨Fintype.card (Σ t, C t), fun s hs => ?_⟩
  have inj : Set.InjOn color (s : Set G) := by
    intro x hx y hy e
    by_contra hn
    exact hs hx hy hn (same x y e).eq
  simpa using Finset.card_le_card_of_injOn color (s := s) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) inj


theorem no_nested_clique {α σ : Type*} (Γ : SimpleGraph α)
    (h : ∀ s : Set α, Γ.IsClique s → s.Finite)
    (D : σ → Set α) (s₀ : σ) (v : σ → α) (step : σ → σ)
    (hm : ∀ s, v s ∈ D s) (hs : ∀ s, D (step s) ⊆ D s)
    (he : ∀ s y, y ∈ D (step s) → Γ.Adj (v s) y) : False := by
  let seq : ℕ → σ := Nat.rec s₀ (fun _ s => step s)
  have sub (n : ℕ) : D (seq (n+1)) ⊆ D (seq n) := hs _
  have mono : Antitone (fun n => D (seq n)) := antitone_nat_of_succ_le sub
  have edge {n m : ℕ} (hnm : n < m) : Γ.Adj (v (seq n)) (v (seq m)) :=
    he _ _ (mono hnm (hm _))
  have adj {n m : ℕ} (hnm : n ≠ m) : Γ.Adj (v (seq n)) (v (seq m)) :=
    (lt_or_gt_of_ne hnm).elim edge (fun hlt => (edge hlt).symm)
  let f (n : ℕ) := v (seq n)
  have clique : Γ.IsClique (Set.range f) := by
    intro x ⟨n, hx⟩ y ⟨m, hy⟩ hne
    subst x
    subst y
    exact adj (fun e => hne (congrArg f e))
  haveI : Finite (Set.range f) := (h _ clique).to_subtype
  haveI : Finite ℕ := Finite.of_injective
    (fun n : ℕ => (⟨f n,n,rfl⟩ : Set.range f)) (by
      intro n m enm
      by_contra hn
      exact (adj hn).ne (congrArg Subtype.val enm))
  exact not_finite ℕ


private theorem exists_finite_degrees {α ι : Type*} (Γ : SimpleGraph α)
    (h : ∀ s : Set α, Γ.IsClique s → s.Finite) (f : ι → α)
    {S : Set ι} (hS : S.Infinite) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ i ∈ T, {j | j ∈ T ∧ Γ.Adj (f i) (f j)}.Finite := by
  classical
  by_contra hn
  let State := {T : Set ι // T ⊆ S ∧ T.Infinite}
  have progress (s : State) :
      ∃ i ∈ s.val, {j | j ∈ s.val ∧ Γ.Adj (f i) (f j)}.Infinite := by
    by_contra! hf
    exact hn ⟨s.val,s.2.1,s.2.2,hf⟩
  choose v hv hd using progress
  let step (s : State) : State :=
    ⟨{j | j ∈ s.val ∧ Γ.Adj (f (v s)) (f j)}, fun j hj => s.2.1 hj.1, hd s⟩
  apply no_nested_clique Γ h (fun s : State => f '' s.val) ⟨S,(fun _ hj => hj),hS⟩
    (fun s => f (v s)) step (fun s => ⟨v s,hv s,rfl⟩)
  · rintro s _ ⟨j,hj,rfl⟩
    exact ⟨j,hj.1,rfl⟩
  · rintro s _ ⟨j,hj,rfl⟩
    exact hj.2

private theorem fc_of_finite_cliques
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (g : G) : (Set.range fun x : G => x * g * x⁻¹).Finite := by
  classical
  by_contra hi
  let c := fun x : G => x * g * x⁻¹
  let S := Set.range c
  have huniv : (Set.univ : Set S).Infinite := by
    intro hf
    haveI : Finite S := Set.finite_univ_iff.mp hf
    exact hi (Set.toFinite S)
  let a (i : S) : G := i.property.choose
  have ha (i : S) : c (a i) = i.val := i.property.choose_spec
  let Γ := Erdos1098.nonCommutingGraph G
  obtain ⟨T, -, hT, deg⟩ := exists_finite_degrees Γ h a huniv
  obtain ⟨U, hUT, hU, deg'⟩ := exists_finite_degrees Γ h (fun i => g * a i) hT
  obtain ⟨i, hiU⟩ := hU.nonempty
  apply hU
  apply ((deg i (hUT hiU)).union (deg' i hiU) |>.insert i).subset
  intro j hj
  by_cases e : j = i
  · exact Or.inl e
  apply Or.inr
  by_cases hab : Commute (a i) (a j)
  · right
    refine ⟨hj, ?_⟩
    intro heq
    have he := (coset_commute_iff hab).1 (show Commute (g * a i) (g * a j) from heq)
    apply e
    apply Subtype.ext
    exact (ha j).symm.trans (he.symm.trans (ha i))
  · exact Or.inl ⟨hUT hj,hab⟩


private def fiber (B : List G) (t : G) : Set G :=
  {x | ∀ b ∈ B, x * b * x⁻¹ = t * b * t⁻¹}

private theorem exists_abelian_fiber
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ (B : List G) (t : G), ∀ x ∈ fiber B t, ∀ y ∈ fiber B t, Commute x y := by
  classical
  by_contra! hn
  let D (s : List G × G) := fiber s.1 s.2
  have bad (s : List G × G) : ∃ x ∈ D s, ∃ y ∈ D s, ¬ Commute x y := hn s.1 s.2
  choose v hv w hw hbad using bad
  let advance (s : List G × G) : List G × G := (v s :: s.1, w s)
  apply no_nested_clique _ h D ([], 1) v advance hv
  · intro s z hz b hb
    exact (hz b (List.mem_cons_of_mem _ hb)).trans (hw s b hb)
  · intro s z hz hcomm
    have he := hz (v s) (List.mem_cons_self ..)
    have hc : z * v s = v s * z := hcomm.symm
    have hwv : w s * v s * (w s)⁻¹ = v s := by rw [← he, hc]; group
    apply hbad s
    change v s * w s = w s * v s
    calc
      v s * w s = (w s * v s * (w s)⁻¹) * w s := congrArg (· * w s) hwv.symm
      _ = w s * v s := by group

private theorem bounded_of_fc
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (fc : ∀ b : G, (Set.range fun x : G => x * b * x⁻¹).Finite) :
    ∃ n : ℕ, ∀ s : Finset G, (Erdos1098.nonCommutingGraph G).IsClique (s : Set G) →
      s.card ≤ n := by
  classical
  obtain ⟨B,t,ht⟩ := exists_abelian_fiber h
  let T := {b : G // b ∈ B.toFinset}
  let C (b : T) := Set.range (fun x : G => x * b.val * x⁻¹)
  haveI (b : T) : Finite (C b) := (fc b.val).to_subtype
  let row (x : G) (b : T) : C b := ⟨x * b.val * x⁻¹, x, rfl⟩
  let I := Set.range row
  let rep (i : I) : G := i.property.choose
  have hr (x : G) : row (rep ⟨row x, x, rfl⟩) = row x :=
    (show (row x) ∈ Set.range row from ⟨x,rfl⟩).choose_spec
  apply bounded_of_finite_translate_cover h (fun i : I => rep i * t⁻¹)
    (fun z : fiber B t => (z : G)) (fun x y => ht x x.2 y y.2)
  intro x
  let i : I := ⟨row x,x,rfl⟩
  refine ⟨i, ⟨t * (rep i)⁻¹ * x, ?_⟩, ?_⟩
  · intro b hb
    let b' : T := ⟨b, List.mem_toFinset.mpr hb⟩
    have he : rep i * b * (rep i)⁻¹ = x * b * x⁻¹ :=
      congrArg Subtype.val (congrFun (hr x) b')
    calc
      _ = (t * (rep i)⁻¹) * (x * b * x⁻¹) * (rep i * t⁻¹) := by group
      _ = t * b * t⁻¹ := by rw [← he]; group
  · change x = (rep i * t⁻¹) * (t * (rep i)⁻¹ * x)
    group

theorem result : type_of% @Erdos1098.erdos_1098 := by
  intro G inst h
  exact bounded_of_fc h (fc_of_finite_cliques h)
end Submission