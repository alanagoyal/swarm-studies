import FormalConjectures.ErdosProblems.«1098»

/-!
# Proof of Erdős Problem 1098 (B. H. Neumann's 1976 Theorem)

We prove that if the non-commuting graph of a group `G` has no infinite clique,
then the center of `G` has finite index in `G`, and hence the sizes of finite
cliques are bounded above by `(Subgroup.center G).index`.
-/

namespace Submission

private lemma exists_mk_eq {G : Type*} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    ∃ x : G, (QuotientGroup.mk x : G ⧸ H) = q :=
  Quotient.inductionOn' q (fun x => ⟨x, rfl⟩)

private lemma finiteIndex_of_finite_quot {G : Type*} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] : H.FiniteIndex := by
  refine ⟨?_⟩
  rw [Subgroup.index]
  let _ := Fintype.ofFinite (G ⧸ H)
  rw [Nat.card_eq_fintype_card]
  have : Nonempty (G ⧸ H) := ⟨QuotientGroup.mk 1⟩
  exact Fintype.card_ne_zero

private lemma exists_mk_not_mem_of_not_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    (hinf : ¬ H.FiniteIndex) (s : Finset (G ⧸ H)) :
    ∃ y : G, (QuotientGroup.mk y : G ⧸ H) ∉ s := by
  by_contra h
  push Not at h
  have hall : ∀ q : G ⧸ H, q ∈ s := fun q => Quotient.inductionOn' q h
  have : Finite (G ⧸ H) := Finite.of_injective (fun q : G ⧸ H => (⟨q, hall q⟩ : s))
    (fun _ _ hq => congrArg Subtype.val hq)
  exact hinf (finiteIndex_of_finite_quot H)

private lemma finiteIndex_top {G : Type*} [Group G] : (⊤ : Subgroup G).FiniteIndex := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := ⟨fun q₁ q₂ => by
    obtain ⟨x₁, rfl⟩ := exists_mk_eq ⊤ q₁
    obtain ⟨x₂, rfl⟩ := exists_mk_eq ⊤ q₂
    exact QuotientGroup.eq.mpr trivial⟩
  exact finiteIndex_of_finite_quot ⊤

private lemma finiteIndex_inf {G : Type*} [Group G] (H K : Subgroup G)
    [H.FiniteIndex] [K.FiniteIndex] : (H ⊓ K).FiniteIndex := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  let rep : G ⧸ (H ⊓ K) → G := fun q => Classical.choose (exists_mk_eq (H ⊓ K) q)
  have hrep : ∀ q, (QuotientGroup.mk (rep q) : G ⧸ (H ⊓ K)) = q :=
    fun q => Classical.choose_spec (exists_mk_eq (H ⊓ K) q)
  let f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) :=
    fun q => (QuotientGroup.mk (rep q), QuotientGroup.mk (rep q))
  have hf : Function.Injective f := by
    intro q₁ q₂ heq
    have hH : (rep q₁)⁻¹ * rep q₂ ∈ H := QuotientGroup.eq.mp (congrArg Prod.fst heq)
    have hK : (rep q₁)⁻¹ * rep q₂ ∈ K := QuotientGroup.eq.mp (congrArg Prod.snd heq)
    have hHK : (QuotientGroup.mk (rep q₁) : G ⧸ (H ⊓ K)) = QuotientGroup.mk (rep q₂) :=
      QuotientGroup.eq.mpr ⟨hH, hK⟩
    rw [hrep q₁, hrep q₂] at hHK
    exact hHK
  have : Finite (G ⧸ (H ⊓ K)) := Finite.of_injective f hf
  exact finiteIndex_of_finite_quot (H ⊓ K)

private lemma finiteIndex_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hle : H ≤ K) [H.FiniteIndex] : K.FiniteIndex := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let rep : G ⧸ K → G := fun q => Classical.choose (exists_mk_eq K q)
  have hrep : ∀ q, (QuotientGroup.mk (rep q) : G ⧸ K) = q :=
    fun q => Classical.choose_spec (exists_mk_eq K q)
  let f : G ⧸ K → G ⧸ H := fun q => QuotientGroup.mk (rep q)
  have hf : Function.Injective f := by
    intro q₁ q₂ heq
    have hH : (rep q₁)⁻¹ * rep q₂ ∈ H := QuotientGroup.eq.mp heq
    have hK : (QuotientGroup.mk (rep q₁) : G ⧸ K) = QuotientGroup.mk (rep q₂) :=
      QuotientGroup.eq.mpr (hle hH)
    rw [hrep q₁, hrep q₂] at hK
    exact hK
  have : Finite (G ⧸ K) := Finite.of_injective f hf
  exact finiteIndex_of_finite_quot K

private lemma finiteIndex_biInf {G ι : Type*} [Group G]
    (s : Finset ι) (f : ι → Subgroup G) (hf : ∀ i ∈ s, (f i).FiniteIndex) :
    (⨅ i ∈ s, f i).FiniteIndex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (⨅ i ∈ (∅ : Finset ι), f i) = ⊤ := by simp
    rw [heq]
    exact finiteIndex_top
  | @insert a s ha ih =>
    have heq : (⨅ i ∈ insert a s, f i) = f a ⊓ (⨅ i ∈ s, f i) := by
      apply le_antisymm
      · exact le_inf (iInf₂_le a (Finset.mem_insert_self a s))
          (le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi))
      · exact le_iInf₂ fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact inf_le_left
          · exact inf_le_right.trans (iInf₂_le i hi)
    rw [heq]
    have : (f a).FiniteIndex := hf a (Finset.mem_insert_self a s)
    have : (⨅ i ∈ s, f i).FiniteIndex :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact finiteIndex_inf (f a) (⨅ i ∈ s, f i)

private lemma exists_coset_reps {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ T : Finset G, ∀ g : G, ∃ t ∈ T, ∃ h ∈ H, g = t * h := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (G ⧸ H)
  let rep : G ⧸ H → G := fun q => Classical.choose (exists_mk_eq H q)
  refine ⟨Finset.univ.image rep, fun g => ?_⟩
  let q : G ⧸ H := QuotientGroup.mk g
  refine ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, (rep q)⁻¹ * g, ?_, by group⟩
  have hrep : (QuotientGroup.mk (rep q) : G ⧸ H) = QuotientGroup.mk g :=
    Classical.choose_spec (exists_mk_eq H q)
  exact QuotientGroup.eq.mp hrep

/-- B. H. Neumann's 1954 Lemma (weak form): a group cannot be covered by finitely many
left cosets of subgroups of infinite index. -/
private lemma exists_not_mem_cosets_of_not_finiteIndex {G : Type*} [Group G]
    [DecidableEq (Subgroup G)] :
    ∀ n : ℕ, ∀ s : Finset (G × Subgroup G),
      (s.image Prod.snd).card ≤ n →
      (∀ p ∈ s, ¬ p.2.FiniteIndex) →
      ∃ g : G, ∀ p ∈ s, ∀ h ∈ p.2, g ≠ p.1 * h := by
  intro n
  induction n with
  | zero =>
    intro s hcard _
    have hempty : s = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < (s.image Prod.snd).card :=
        Finset.card_pos.mpr ⟨p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      omega
    subst hempty
    exact ⟨1, by simp⟩
  | succ n ih =>
    intro s hcard hinf
    classical
    by_cases hs : s = ∅
    · subst hs
      exact ⟨1, by simp⟩
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    let H : Subgroup G := p₀.2
    have hH_mem : H ∈ s.image Prod.snd := Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩
    have hH_inf : ¬ H.FiniteIndex := hinf p₀ hp₀
    let s₁ := s.filter (fun p => p.2 = H)
    let s₂ := s.filter (fun p => p.2 ≠ H)
    have hs₂_sub : s₂.image Prod.snd ⊆ (s.image Prod.snd).erase H := by
      intro K hK
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨hps, hpH⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨hpH, Finset.mem_image.mpr ⟨p, hps, rfl⟩⟩
    have hs₂_card : (s₂.image Prod.snd).card ≤ n := by
      have h1 := Finset.card_le_card hs₂_sub
      have h2 := Finset.card_erase_of_mem hH_mem
      omega
    let Q : Finset (G ⧸ H) := s₁.image (fun p => (QuotientGroup.mk p.1 : G ⧸ H))
    obtain ⟨y, hyQ⟩ := exists_mk_not_mem_of_not_finiteIndex H hH_inf Q
    by_contra hcov
    push Not at hcov
    have hyH : ∀ h ∈ H, ∃ p ∈ s₂, ∃ k ∈ p.2, y * h = p.1 * k := by
      intro h hh
      obtain ⟨p, hp, k, hk, heq⟩ := hcov (y * h)
      by_cases hpH : p.2 = H
      · exfalso
        have hp₁ : p ∈ s₁ := Finset.mem_filter.mpr ⟨hp, hpH⟩
        have hkH : k ∈ H := hpH ▸ hk
        have hmem : p.1⁻¹ * y ∈ H := by
          have : p.1⁻¹ * y = k * h⁻¹ := by
            calc p.1⁻¹ * y = p.1⁻¹ * (y * h) * h⁻¹ := by group
              _ = p.1⁻¹ * (p.1 * k) * h⁻¹ := by rw [heq]
              _ = k * h⁻¹ := by group
          rw [this]
          exact H.mul_mem hkH (H.inv_mem hh)
        have hqeq : (QuotientGroup.mk p.1 : G ⧸ H) = QuotientGroup.mk y :=
          QuotientGroup.eq.mpr hmem
        exact hyQ (Finset.mem_image.mpr ⟨p, hp₁, hqeq⟩)
      · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpH⟩, k, hk, heq⟩
    let s' : Finset (G × Subgroup G) :=
      s₂ ∪ (s₁ ×ˢ s₂).image (fun q => (q.1.1 * y⁻¹ * q.2.1, q.2.2))
    have hs'_sub : s'.image Prod.snd ⊆ s₂.image Prod.snd := by
      intro K hK
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hK
      rcases Finset.mem_union.mp hp with hp₂ | hp_img
      · exact Finset.mem_image.mpr ⟨p, hp₂, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp_img
        exact Finset.mem_image.mpr ⟨q.2, (Finset.mem_product.mp hq).2, rfl⟩
    have hs'_card : (s'.image Prod.snd).card ≤ n :=
      (Finset.card_le_card hs'_sub).trans hs₂_card
    have hs'_inf : ∀ p ∈ s', ¬ p.2.FiniteIndex := by
      intro p hp
      have hmem : p.2 ∈ s₂.image Prod.snd := hs'_sub (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
      rw [← hqeq]
      exact hinf q (Finset.mem_filter.mp hq).1
    obtain ⟨g, hg⟩ := ih s' hs'_card hs'_inf
    obtain ⟨p, hp, h, hh, hgeq⟩ := hcov g
    by_cases hpH : p.2 = H
    · have hp₁ : p ∈ s₁ := Finset.mem_filter.mpr ⟨hp, hpH⟩
      have hhH : h ∈ H := hpH ▸ hh
      obtain ⟨p₂, hp₂, k, hk, hyheq⟩ := hyH h hhH
      have hp' : (p.1 * y⁻¹ * p₂.1, p₂.2) ∈ s' :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(p, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, rfl⟩)
      apply hg (p.1 * y⁻¹ * p₂.1, p₂.2) hp' k hk
      calc g = p.1 * h := hgeq
        _ = p.1 * y⁻¹ * (y * h) := by group
        _ = p.1 * y⁻¹ * (p₂.1 * k) := by rw [hyheq]
        _ = p.1 * y⁻¹ * p₂.1 * k := by group
    · have hp₂ : p ∈ s₂ := Finset.mem_filter.mpr ⟨hp, hpH⟩
      exact hg p (Finset.mem_union_left _ hp₂) h hh hgeq

/-- B. H. Neumann's 1954 Lemma (strong form for subgroups): if a group is covered by
finitely many subgroups, then the finite-index subgroups among them already cover it. -/
private lemma cover_by_finiteIndex_of_cover {G : Type*} [Group G]
    (s : Finset (Subgroup G))
    (hcov : ∀ g : G, ∃ H ∈ s, g ∈ H) :
    ∀ g : G, ∃ H ∈ s, H.FiniteIndex ∧ g ∈ H := by
  classical
  let s_fin := s.filter (fun H => H.FiniteIndex)
  let s_inf := s.filter (fun H => ¬ H.FiniteIndex)
  let N : Subgroup G := ⨅ H ∈ s_fin, H
  have : N.FiniteIndex :=
    finiteIndex_biInf s_fin id (fun H hH => (Finset.mem_filter.mp hH).2)
  intro g
  by_contra hg
  push Not at hg
  have hN : ∀ n ∈ N, ∃ K ∈ s_inf, g * n ∈ K := by
    intro n hn
    obtain ⟨K, hK, hgnK⟩ := hcov (g * n)
    by_cases hKfin : K.FiniteIndex
    · exfalso
      have hK_mem : K ∈ s_fin := Finset.mem_filter.mpr ⟨hK, hKfin⟩
      have hNle : N ≤ K := iInf₂_le K hK_mem
      have hnK : n ∈ K := hNle hn
      have hgK : g ∈ K := by
        have : g = g * n * n⁻¹ := by group
        rw [this]
        exact K.mul_mem hgnK (K.inv_mem hnK)
      exact hg K hK hKfin hgK
    · exact ⟨K, Finset.mem_filter.mpr ⟨hK, hKfin⟩, hgnK⟩
  obtain ⟨T, hT⟩ := exists_coset_reps N
  let s' : Finset (G × Subgroup G) :=
    (T ×ˢ s_inf).image (fun p => (p.1 * g⁻¹, p.2))
  have hs'_inf : ∀ p ∈ s', ¬ p.2.FiniteIndex := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
  obtain ⟨x, hx⟩ := exists_not_mem_cosets_of_not_finiteIndex
    (s'.image Prod.snd).card s' le_rfl hs'_inf
  obtain ⟨t, ht, n, hn, hxeq⟩ := hT x
  obtain ⟨K, hK, hgnK⟩ := hN n hn
  have hp' : (t * g⁻¹, K) ∈ s' :=
    Finset.mem_image.mpr ⟨(t, K), Finset.mem_product.mpr ⟨ht, hK⟩, rfl⟩
  apply hx (t * g⁻¹, K) hp' (g * n) hgnK
  calc x = t * n := hxeq
    _ = t * g⁻¹ * (g * n) := by group

/-- Step 1 of B. H. Neumann's 1976 theorem: if the non-commuting graph of `G` has no
infinite clique, then every element of `G` has a centralizer of finite index (so `G`
is an FC-group). -/
private lemma centralizer_finiteIndex_of_clique_finite {G : Type*} [Group G]
    (hfin : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite)
    (x : G) :
    (Subgroup.centralizer ({x} : Set G)).FiniteIndex := by
  classical
  let S : Set (Set G) :=
    {s | (Erdos1098.nonCommutingGraph G).IsClique s ∧ x ∈ s}
  have hS : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain
    by_cases hc : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · intro u hu v hv huv
        obtain ⟨s₁, hs₁c, hus₁⟩ := Set.mem_sUnion.mp hu
        obtain ⟨s₂, hs₂c, hvs₂⟩ := Set.mem_sUnion.mp hv
        rcases hchain.total hs₁c hs₂c with hsub | hsub
        · exact (hcS hs₂c).1 (hsub hus₁) hvs₂ huv
        · exact (hcS hs₁c).1 hus₁ (hsub hvs₂) huv
      · obtain ⟨s₀, hs₀⟩ := hc
        exact Set.mem_sUnion.mpr ⟨s₀, hs₀, (hcS hs₀).2⟩
    · refine ⟨{x}, ⟨?_, Set.mem_singleton x⟩, fun s hs => (hc ⟨s, hs⟩).elim⟩
      intro u hu v hv huv
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at huv
      exact (huv rfl).elim
  obtain ⟨M, hM⟩ := zorn_subset S hS
  have hM_clique : (Erdos1098.nonCommutingGraph G).IsClique M := hM.prop.1
  have hxM : x ∈ M := hM.prop.2
  have hM_fin : M.Finite := hfin M hM_clique
  let Mfin : Finset G := hM_fin.toFinset
  let cs : Finset (Subgroup G) := Mfin.image (fun a => Subgroup.centralizer ({a} : Set G))
  have hcov : ∀ g : G, ∃ H ∈ cs, g ∈ H := by
    intro g
    by_contra hg
    push Not at hg
    have hng : ∀ a ∈ M, a * g ≠ g * a := by
      intro a ha hcomm
      have ha_fin : a ∈ Mfin := hM_fin.mem_toFinset.mpr ha
      have hH_mem : Subgroup.centralizer ({a} : Set G) ∈ cs :=
        Finset.mem_image.mpr ⟨a, ha_fin, rfl⟩
      apply hg _ hH_mem
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact hcomm
    have hins : insert g M ∈ S := by
      refine ⟨?_, Set.mem_insert_of_mem g hxM⟩
      intro u hu v hv huv
      rcases Set.mem_insert_iff.mp hu with rfl | huM <;>
        rcases Set.mem_insert_iff.mp hv with rfl | hvM
      · exact (huv rfl).elim
      · exact (hng v hvM).symm
      · exact hng u huM
      · exact hM_clique huM hvM huv
    have hsub : insert g M ⊆ M := hM.le_of_ge hins (Set.subset_insert g M)
    have hgM : g ∈ M := hsub (Set.mem_insert g M)
    exact hng g hgM rfl
  obtain ⟨H, hHcs, hHfin, hxH⟩ := cover_by_finiteIndex_of_cover cs hcov x
  obtain ⟨a, ha_fin, rfl⟩ := Finset.mem_image.mp hHcs
  have haM : a ∈ M := hM_fin.mem_toFinset.mp ha_fin
  have hax : a * x = x * a :=
    Subgroup.mem_centralizer_iff.mp hxH a (Set.mem_singleton a)
  have haeq : a = x := by
    by_contra hne
    exact hM_clique haM hxM hne hax
  subst haeq
  exact hHfin

/-- In an FC-group whose center has infinite index, the centralizer of any finite set
is non-abelian. -/
private lemma exists_noncomm_in_centralizer {G : Type*} [Group G]
    (hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex)
    (hinf : ¬ (Subgroup.center G).FiniteIndex)
    (F : Finset G) :
    ∃ a b : G, a ∈ Subgroup.centralizer (F : Set G) ∧
      b ∈ Subgroup.centralizer (F : Set G) ∧ a * b ≠ b * a := by
  let H : Subgroup G := Subgroup.centralizer (F : Set G)
  have hle : (⨅ x ∈ F, Subgroup.centralizer ({x} : Set G)) ≤ H := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro m hm
    have hsub : (⨅ x ∈ F, Subgroup.centralizer ({x} : Set G)) ≤
        Subgroup.centralizer ({m} : Set G) := iInf₂_le m (Finset.mem_coe.mp hm)
    exact Subgroup.mem_centralizer_iff.mp (hsub hg) m (Set.mem_singleton m)
  have : (⨅ x ∈ F, Subgroup.centralizer ({x} : Set G)).FiniteIndex :=
    finiteIndex_biInf F (fun x => Subgroup.centralizer ({x} : Set G)) (fun x _ => hfc x)
  have : H.FiniteIndex := finiteIndex_of_le hle
  by_contra hcomm
  push Not at hcomm
  obtain ⟨T, hT⟩ := exists_coset_reps H
  let Z₀ : Subgroup G := H ⊓ (⨅ t ∈ T, Subgroup.centralizer ({t} : Set G))
  have : (⨅ t ∈ T, Subgroup.centralizer ({t} : Set G)).FiniteIndex :=
    finiteIndex_biInf T (fun t => Subgroup.centralizer ({t} : Set G)) (fun t _ => hfc t)
  have : Z₀.FiniteIndex := finiteIndex_inf H _
  have hZ₀le : Z₀ ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨t, ht, h, hh, rfl⟩ := hT g
    have hzH : z ∈ H := hz.1
    have hhz : h * z = z * h := hcomm h z hh hzH
    have htz : t * z = z * t := by
      have hsub : (⨅ t ∈ T, Subgroup.centralizer ({t} : Set G)) ≤
          Subgroup.centralizer ({t} : Set G) := iInf₂_le t ht
      exact Subgroup.mem_centralizer_iff.mp (hsub hz.2) t (Set.mem_singleton t)
    calc t * h * z = t * (h * z) := mul_assoc _ _ _
      _ = t * (z * h) := by rw [hhz]
      _ = t * z * h := (mul_assoc _ _ _).symm
      _ = z * t * h := by rw [htz]
      _ = z * (t * h) := mul_assoc _ _ _
  exact hinf (finiteIndex_of_le hZ₀le)

private noncomputable def nextPair {G : Type*} [Group G]
    (hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex)
    (hinf : ¬ (Subgroup.center G).FiniteIndex)
    (F : Finset G) : G × G :=
  let h := exists_noncomm_in_centralizer hfc hinf F
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma nextPair_spec {G : Type*} [Group G]
    (hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex)
    (hinf : ¬ (Subgroup.center G).FiniteIndex)
    (F : Finset G) :
    (nextPair hfc hinf F).1 ∈ Subgroup.centralizer (F : Set G) ∧
    (nextPair hfc hinf F).2 ∈ Subgroup.centralizer (F : Set G) ∧
    (nextPair hfc hinf F).1 * (nextPair hfc hinf F).2 ≠
      (nextPair hfc hinf F).2 * (nextPair hfc hinf F).1 :=
  Classical.choose_spec (Classical.choose_spec (exists_noncomm_in_centralizer hfc hinf F))

private noncomputable def accumF {G : Type*} [Group G] [DecidableEq G]
    (hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex)
    (hinf : ¬ (Subgroup.center G).FiniteIndex) : ℕ → Finset G
  | 0 => ∅
  | n + 1 =>
    let p := nextPair hfc hinf (accumF hfc hinf n)
    insert p.1 (insert p.2 (accumF hfc hinf n))

private lemma accumF_mono {G : Type*} [Group G] [DecidableEq G]
    (hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex)
    (hinf : ¬ (Subgroup.center G).FiniteIndex) :
    ∀ {m n : ℕ}, m ≤ n → accumF hfc hinf m ⊆ accumF hfc hinf n := by
  intro m n hmn
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ih hx))

private def prodPrefix {G : Type*} [Group G] (b : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => prodPrefix b n * b n

private def prodSeg {G : Type*} [Group G] (b : ℕ → G) : ℕ → ℕ → G
  | _, 0 => 1
  | i, d + 1 => prodSeg b i d * b (i + d)

private lemma prodPrefix_add {G : Type*} [Group G] (b : ℕ → G) (i d : ℕ) :
    prodPrefix b (i + d) = prodPrefix b i * prodSeg b i d := by
  induction d with
  | zero => simp [prodSeg]
  | succ d ih =>
    calc prodPrefix b (i + (d + 1))
        = prodPrefix b (i + d) * b (i + d) := rfl
      _ = prodPrefix b i * prodSeg b i d * b (i + d) := by rw [ih]
      _ = prodPrefix b i * (prodSeg b i d * b (i + d)) := mul_assoc _ _ _
      _ = prodPrefix b i * prodSeg b i (d + 1) := rfl

private lemma commute_prodPrefix {G : Type*} [Group G] (b : ℕ → G) (x : G) :
    ∀ n : ℕ, (∀ k < n, b k * x = x * b k) → prodPrefix b n * x = x * prodPrefix b n
  | 0, _ => by simp [prodPrefix]
  | n + 1, h => by
    have ih := commute_prodPrefix b x n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hn := h n (Nat.lt_succ_self n)
    calc prodPrefix b (n + 1) * x
        = prodPrefix b n * b n * x := rfl
      _ = prodPrefix b n * (b n * x) := mul_assoc _ _ _
      _ = prodPrefix b n * (x * b n) := by rw [hn]
      _ = prodPrefix b n * x * b n := (mul_assoc _ _ _).symm
      _ = x * prodPrefix b n * b n := by rw [ih]
      _ = x * (prodPrefix b n * b n) := mul_assoc _ _ _

private lemma commute_prodSeg {G : Type*} [Group G] (b : ℕ → G) (x : G) (i : ℕ) :
    ∀ d : ℕ, (∀ k, i ≤ k → k < i + d → b k * x = x * b k) →
      prodSeg b i d * x = x * prodSeg b i d
  | 0, _ => by simp [prodSeg]
  | d + 1, h => by
    have ih := commute_prodSeg b x i d (fun k hk1 hk2 => h k hk1 (by omega))
    have hd := h (i + d) (Nat.le_add_right i d) (by omega)
    calc prodSeg b i (d + 1) * x
        = prodSeg b i d * b (i + d) * x := rfl
      _ = prodSeg b i d * (b (i + d) * x) := mul_assoc _ _ _
      _ = prodSeg b i d * (x * b (i + d)) := by rw [hd]
      _ = prodSeg b i d * x * b (i + d) := (mul_assoc _ _ _).symm
      _ = x * prodSeg b i d * b (i + d) := by rw [ih]
      _ = x * (prodSeg b i d * b (i + d)) := mul_assoc _ _ _

/-- B. H. Neumann's 1976 Theorem: if the non-commuting graph of `G` has no infinite clique,
then the center of `G` has finite index in `G`. -/
private lemma center_finiteIndex_of_clique_finite (G : Type*) [Group G]
    (hfin : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    (Subgroup.center G).FiniteIndex := by
  classical
  have hfc : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex :=
    centralizer_finiteIndex_of_clique_finite hfin
  by_contra hinf
  let a : ℕ → G := fun n => (nextPair hfc hinf (accumF hfc hinf n)).1
  let b : ℕ → G := fun n => (nextPair hfc hinf (accumF hfc hinf n)).2
  have hne : ∀ n, a n * b n ≠ b n * a n := fun n => (nextPair_spec hfc hinf (accumF hfc hinf n)).2.2
  have hmem_a : ∀ {k n}, k < n → a k ∈ accumF hfc hinf n := fun hkn =>
    accumF_mono hfc hinf hkn (Finset.mem_insert_self _ _)
  have hmem_b : ∀ {k n}, k < n → b k ∈ accumF hfc hinf n := fun hkn =>
    accumF_mono hfc hinf hkn (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcomm_aa : ∀ {k n}, k < n → a k * a n = a n * a k := fun hkn =>
    Subgroup.mem_centralizer_iff.mp
      (nextPair_spec hfc hinf (accumF hfc hinf _)).1 (a _) (Finset.mem_coe.mpr (hmem_a hkn))
  have hcomm_ba : ∀ {k n}, k < n → b k * a n = a n * b k := fun hkn =>
    Subgroup.mem_centralizer_iff.mp
      (nextPair_spec hfc hinf (accumF hfc hinf _)).1 (b _) (Finset.mem_coe.mpr (hmem_b hkn))
  have hcomm_ab : ∀ {k n}, k < n → a k * b n = b n * a k := fun hkn =>
    Subgroup.mem_centralizer_iff.mp
      (nextPair_spec hfc hinf (accumF hfc hinf _)).2.1 (a _) (Finset.mem_coe.mpr (hmem_a hkn))
  have hcomm_bb : ∀ {k n}, k < n → b k * b n = b n * b k := fun hkn =>
    Subgroup.mem_centralizer_iff.mp
      (nextPair_spec hfc hinf (accumF hfc hinf _)).2.1 (b _) (Finset.mem_coe.mpr (hmem_b hkn))
  let c : ℕ → G := fun n => prodPrefix b n * a n
  have hc_lt : ∀ i j : ℕ, i < j → c i * c j ≠ c j * c i := by
    intro i j hij
    let d := j - (i + 1)
    have hj : j = (i + 1) + d := by omega
    let p := prodPrefix b i
    let s := prodSeg b (i + 1) d
    let q := s * a j
    have hci : c i = p * a i := rfl
    have hpb : prodPrefix b j = p * b i * s := by
      rw [hj, prodPrefix_add b (i + 1) d]
      rfl
    have hcj : c j = p * b i * q := by
      calc c j = prodPrefix b j * a j := rfl
        _ = p * b i * s * a j := by rw [hpb]
        _ = p * b i * q := mul_assoc _ _ _
    have hp_ai : p * a i = a i * p :=
      commute_prodPrefix b (a i) i (fun k hk => hcomm_ba hk)
    have hp_bi : p * b i = b i * p :=
      commute_prodPrefix b (b i) i (fun k hk => hcomm_bb hk)
    have hs_ai : s * a i = a i * s :=
      commute_prodSeg b (a i) (i + 1) d (fun k hk _ => (hcomm_ab (by omega)).symm)
    have hq_ai : q * a i = a i * q := by
      calc q * a i = s * (a j * a i) := mul_assoc _ _ _
        _ = s * (a i * a j) := by rw [← hcomm_aa hij]
        _ = s * a i * a j := (mul_assoc _ _ _).symm
        _ = a i * s * a j := by rw [hs_ai]
        _ = a i * q := mul_assoc _ _ _
    have hp_s : p * s = s * p :=
      commute_prodPrefix b s i (fun k hk =>
        (commute_prodSeg b (b k) (i + 1) d (fun m hm _ => (hcomm_bb (by omega)).symm)).symm)
    have hp_aj : p * a j = a j * p :=
      commute_prodPrefix b (a j) i (fun k hk => hcomm_ba (lt_trans hk hij))
    have hq_p : q * p = p * q := by
      calc q * p = s * (a j * p) := mul_assoc _ _ _
        _ = s * (p * a j) := by rw [← hp_aj]
        _ = s * p * a j := (mul_assoc _ _ _).symm
        _ = p * s * a j := by rw [← hp_s]
        _ = p * q := mul_assoc _ _ _
    have h1 : c i * c j = p * p * (a i * b i) * q := by
      calc c i * c j = p * a i * (p * b i * q) := by rw [hci, hcj]
        _ = p * (a i * p) * b i * q := by group
        _ = p * (p * a i) * b i * q := by rw [← hp_ai]
        _ = p * p * (a i * b i) * q := by group
    have h2 : c j * c i = p * p * (b i * a i) * q := by
      calc c j * c i = p * b i * q * (p * a i) := by rw [hci, hcj]
        _ = p * b i * (q * p) * a i := by group
        _ = p * b i * (p * q) * a i := by rw [hq_p]
        _ = p * (b i * p) * (q * a i) := by group
        _ = p * (p * b i) * (a i * q) := by rw [← hp_bi, hq_ai]
        _ = p * p * (b i * a i) * q := by group
    intro heq
    rw [h1, h2] at heq
    exact hne i (mul_left_cancel (mul_right_cancel heq))
  have hc_clique : (Erdos1098.nonCommutingGraph G).IsClique (Set.range c) := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (congrArg c h)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hc_lt i j hlt
    · exact (hc_lt j i hgt).symm
  have hc_inj : Function.Injective c := by
    intro i j heq
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hc_lt i j hlt (by rw [heq])
    · exact hc_lt j i hgt (by rw [heq])
  exact Set.infinite_range_of_injective hc_inj (hfin (Set.range c) hc_clique)

theorem result : type_of% @Erdos1098.erdos_1098 := by
  intro G _ hfin
  have : (Subgroup.center G).FiniteIndex := center_finiteIndex_of_clique_finite G hfin
  refine ⟨(Subgroup.center G).index, fun s hs => ?_⟩
  have hinj : Set.InjOn (fun g : G => (QuotientGroup.mk g : G ⧸ Subgroup.center G)) s := by
    intro x hx y hy hxy
    by_contra hne
    apply hs hx hy hne
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Subgroup.center G, y = x * z :=
      ⟨x⁻¹ * y, QuotientGroup.eq.mp hxy, by group⟩
    rw [mul_assoc, Subgroup.mem_center_iff.mp hz x, ← mul_assoc]
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  have h1 := Finset.card_le_card_of_injOn _ (t := Finset.univ)
    (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index] at h1
  exact h1

end Submission
