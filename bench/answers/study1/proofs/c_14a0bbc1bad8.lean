import FormalConjectures.ErdosProblems.«1098»
namespace Submission
private theorem path {X I : Type*} (S : I → Set X) (R : X → X → Prop)
    (start : I) (step : ∀ i, ∃ x ∈ S i, ∃ j, S j ⊆ S i ∧ ∀ y ∈ S j, R x y) :
    ∃ f : ℕ → X, ∀ m n, m < n → R (f m) (f n) := by
  classical
  choose x hx j hj hr using step
  let u : ℕ → I := fun n => j^[n] start
  have hu (n : ℕ) : u (n + 1) = j (u n) := Function.iterate_succ_apply' _ _ _
  have hm : Antitone (fun n => S (u n)) := antitone_nat_of_succ_le fun n => by
    simpa only [hu] using hj (u n)
  refine ⟨fun n => x (u n), fun m n h => hr (u m) _ ?_⟩
  rw [← hu]
  exact hm (Nat.succ_le_of_lt h) (hx (u n))

private theorem noSeq {G : Type*} [Group G]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (f : ℕ → G) (hf : ∀ m n, m < n → f m * f n ≠ f n * f m) : False := by
  have hi : Function.Injective f := by
    intro m n he
    rcases lt_trichotomy m n with hm | hm | hm
    · exact False.elim (hf m n hm (by rw [he]))
    · exact hm
    · exact False.elim (hf n m hm (by rw [he]))
  apply Set.infinite_range_of_injective hi (h _ ?_)
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  rcases lt_trichotomy m n with hm | rfl | hm
  · exact hf m n hm
  · exact (hab rfl).elim
  · exact (hf n m hm).symm
private theorem twoColors (R T : ℕ → ℕ → Prop)
    (cover : ∀ i j, i ≠ j → R i j ∨ T i j) :
    (∃ f : ℕ → ℕ, ∀ m n, m < n → R (f m) (f n)) ∨
    (∃ f : ℕ → ℕ, ∀ m n, m < n → T (f m) (f n)) := by
  classical
  by_cases h : ∀ s : Set ℕ, s.Infinite → ∃ x ∈ s, (s ∩ {y | R x y}).Infinite
  · left
    let I := {s : Set ℕ // s.Infinite}
    refine path (I := I) Subtype.val R ⟨Set.univ, Set.infinite_univ⟩ ?_
    intro s
    obtain ⟨x, hx, hinf⟩ := h s.1 s.2
    exact ⟨x, hx, ⟨_, hinf⟩, Set.inter_subset_left, fun _ hy => hy.2⟩
  · right
    push_neg at h
    obtain ⟨s, hs, hb⟩ := h
    let I := {t : Set ℕ // t ⊆ s ∧ t.Infinite}
    refine path (I := I) Subtype.val T ⟨s, Set.Subset.rfl, hs⟩ ?_
    intro t
    obtain ⟨x, hx⟩ := t.2.2.nonempty
    let bad := insert x (s ∩ {y | R x y})
    have hfin : bad.Finite := (show (s ∩ {y | R x y}).Finite from
      by simpa using hb x (t.2.1 hx)).insert x
    have hsub : t.1 \ bad ⊆ t.1 := Set.diff_subset
    refine ⟨x, hx, ⟨t.1 \ bad, hsub.trans t.2.1, t.2.2.diff hfin⟩, hsub, ?_⟩
    intro y hy
    have hi : x ≠ y := fun he => hy.2 (he ▸ Set.mem_insert x _)
    exact (cover x y hi).resolve_left (fun hr => hy.2 (Set.mem_insert_of_mem _ ⟨t.2.1 hy.1, hr⟩))
private theorem finiteCentralizers {G : Type*} [Group G]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (g : G) : (Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  classical
  let C := Subgroup.centralizer ({g} : Set G)
  change C.FiniteIndex
  by_contra hn
  haveI : Infinite (G ⧸ C) := by
    rw [← not_finite_iff_infinite]
    intro hf
    exact hn Subgroup.finiteIndex_of_finite_quotient
  let e := Infinite.natEmbedding (G ⧸ C)
  let a (i : ℕ) : G := (e i).out
  have ha (i : ℕ) : (QuotientGroup.mk (a i) : G ⧸ C) = e i := Quotient.out_eq _
  let R (i j : ℕ) := a i * a j ≠ a j * a i
  let T (i j : ℕ) := (a i * g) * (a j * g) ≠ (a j * g) * (a i * g)
  have cover (i j : ℕ) (hij : i ≠ j) : R i j ∨ T i j := by
    by_contra! hn'
    obtain ⟨hr, ht⟩ := hn'
    have hr' : Commute (a i) (a j) := by simpa [R, Commute, SemiconjBy] using hr
    have ht' : (a i * g) * a j = (a j * g) * a i := by
      exact mul_right_cancel (show (a i*g*a j)*g = (a j*g*a i)*g by
        simpa [T, mul_assoc] using ht)
    apply hij
    apply e.injective
    rw [← ha i, ← ha j, QuotientGroup.eq, Subgroup.mem_centralizer_singleton_iff]
    calc
      (a i)⁻¹ * a j * g = (a i)⁻¹ * (a j * g * a i) * (a i)⁻¹ := by group
      _ = (a i)⁻¹ * (a i * g * a j) * (a i)⁻¹ := by rw [ht']
      _ = g * (a j * (a i)⁻¹) := by group
      _ = g * ((a i)⁻¹ * a j) := by rw [hr'.inv_left.eq]
  rcases twoColors R T cover with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact noSeq h (fun n => a (f n)) hf
  · exact noSeq h (fun n => a (f n) * g) hf

private theorem abelianSubgroup {G : Type*} [Group G]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (fc : ∀ g : G, (Subgroup.centralizer ({g} : Set G)).FiniteIndex) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
  classical
  by_contra! hn
  let I := G × {H : Subgroup G // H.FiniteIndex}
  let S (i : I) : Set G := {x | ∃ w ∈ i.2.1, x = i.1 * w}
  have step (i : I) : ∃ x ∈ S i, ∃ j : I, S j ⊆ S i ∧ ∀ y ∈ S j, x * y ≠ y * x := by
    rcases i with ⟨t, H, hH⟩
    letI : H.FiniteIndex := hH
    letI := fc t
    let K := H ⊓ Subgroup.centralizer ({t} : Set G)
    have hK : K.FiniteIndex := by dsimp [K]; infer_instance
    obtain ⟨a, ha, b, hb, hab⟩ := hn K hK
    have hat : Commute a t := Subgroup.mem_centralizer_singleton_iff.mp ha.2
    have hbt : Commute b t := Subgroup.mem_centralizer_singleton_iff.mp hb.2
    letI := fc a
    let L := K ⊓ Subgroup.centralizer ({a} : Set G)
    have hL : L.FiniteIndex := by dsimp [L, K]; infer_instance
    refine ⟨t * a, ⟨a, ha.1, rfl⟩, (t*b, ⟨L, hL⟩), ?_, ?_⟩
    · rintro y ⟨k, hk, rfl⟩
      exact ⟨b*k, H.mul_mem hb.1 hk.1.1, mul_assoc _ _ _⟩
    · rintro y ⟨k, hk, rfl⟩ he
      have hkt : Commute k t := Subgroup.mem_centralizer_singleton_iff.mp hk.1.2
      have hka : Commute k a := Subgroup.mem_centralizer_singleton_iff.mp hk.2
      have alg (x y : G) (hx : Commute x t) :
          (t*x)*(t*y) = (t*t)*(x*y) := by simp only [mul_assoc, hx.left_comm]
      change (t*a)*(t*b*k) = (t*b*k)*(t*a) at he
      rw [mul_assoc t b k, alg a _ hat, alg (b*k) _ (hbt.mul_left hkt)] at he
      have hc := mul_left_cancel he
      apply hab
      exact mul_right_cancel (show (a*b)*k = (b*a)*k by
        simpa only [mul_assoc, hka.eq] using hc)
  obtain ⟨f, hf⟩ := path S (fun x y => x*y ≠ y*x)
    (1, ⟨⊤, inferInstance⟩) step
  exact noSeq h f hf

private theorem centerIndex {G : Type*} [Group G]
    (fc : ∀ g : G, (Subgroup.centralizer ({g} : Set G)).FiniteIndex)
    (H : Subgroup G) [H.FiniteIndex] (ab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
    (Subgroup.center G).FiniteIndex := by
  classical
  letI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let U : Subgroup G := ⨅ q : G ⧸ H, Subgroup.centralizer ({q.out} : Set G)
  haveI : U.FiniteIndex := Subgroup.finiteIndex_iInf (fun q : G ⧸ H => fc q.out)
  apply Subgroup.finiteIndex_of_le (H := H ⊓ U)
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro g
  let q : G ⧸ H := QuotientGroup.mk g
  have he : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk g := Quotient.out_eq q
  have hw := QuotientGroup.eq.mp he
  have hm : z ∈ Subgroup.centralizer ({q.out} : Set G) :=
    (iInf_le (fun p : G ⧸ H => Subgroup.centralizer ({p.out} : Set G)) q) hz.2
  have h1 : Commute q.out z := (Subgroup.mem_centralizer_singleton_iff.mp hm).symm
  have h2 : Commute (q.out⁻¹ * g) z := ab _ hw _ hz.1
  simpa using (h1.mul_left h2).eq

theorem result : type_of% @Erdos1098.erdos_1098 := by
  classical
  intro G _ h
  have fc := finiteCentralizers h
  obtain ⟨H, hH, ab⟩ := abelianSubgroup h fc
  letI := hH
  letI := centerIndex fc H ab
  let Z := Subgroup.center G
  haveI : Finite (G ⧸ Z) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨Nat.card (G ⧸ Z), fun s hs => ?_⟩
  let f (x : s) : G ⧸ Z := QuotientGroup.mk (x : G)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    apply hs x.2 y.2 hn
    have hz : (x : G)⁻¹ * (y : G) ∈ Z := QuotientGroup.eq.mp he
    have hc := Subgroup.mem_center_iff.mp hz (x : G)
    simpa [mul_assoc] using congrArg (fun k : G => (x : G) * k) hc
  simpa using Nat.card_le_card_of_injective f hi
end Submission
