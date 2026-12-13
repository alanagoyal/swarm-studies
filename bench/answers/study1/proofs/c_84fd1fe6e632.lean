import FormalConjectures.ErdosProblems.«1090»
import Mathlib
open Set Finset
noncomputable section
namespace Birch1090
variable {ι : Type*}
theorem separating (D : Finset (ι → ℝ)) :
    ∃ u : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ D, u x = 0 → x = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a D ha ih =>
    obtain ⟨u, hu⟩ := ih
    by_cases hzero : a = 0
    · refine ⟨u, ?_⟩
      intro x hx h
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hzero
      · exact hu x hx h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact hzero (funext h)
    let v : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    obtain ⟨t, ht⟩ := ((insert a D).image (fun x => -(u x) / v x)).exists_notMem
    refine ⟨u + t • v, ?_⟩
    intro x hx heq
    change u x + t * v x = 0 at heq
    by_cases h : v x = 0
    · rw [h, mul_zero, add_zero] at heq
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hi h).elim
      · exact hu x hx heq
    · exfalso
      apply ht
      apply Finset.mem_image.mpr
      refine ⟨x, hx, ?_⟩
      apply (div_eq_iff h).2
      linarith

theorem project (A : Finset (ι → ℝ)) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ t : ℝ,
        P c - P a = t • (P b - P a) → c - a = t • (b - a) := by
  classical
  let D := (A ×ˢ A).image (fun p => p.1 - p.2)
  obtain ⟨u, hu⟩ := separating D
  let cross (p : (ι → ℝ) × (ι → ℝ)) := u p.2 • p.1 - u p.1 • p.2
  obtain ⟨v, hv⟩ := separating ((D ×ˢ D).image cross)
  let P : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![u, v]
  refine ⟨P, ?_⟩
  intro a ha b hb c hc t h
  let x := c - a
  let y := b - a
  have hx : x ∈ D := Finset.mem_image.mpr ⟨(c,a), Finset.mem_product.mpr ⟨hc, ha⟩, rfl⟩
  have hy : y ∈ D := Finset.mem_image.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb, ha⟩, rfl⟩
  change x = t • y
  have h' : P x = t • P y := by simpa [x, y] using h
  have h₁ : u x = t * u y := congrFun h' 0
  have h₂ : v x = t * v y := congrFun h' 1
  by_cases hzero : u y = 0
  · have hy' := hu y hy hzero
    have hx' := hu x hx (by rw [h₁, hzero, mul_zero])
    simp [hx', hy']
  have hz : cross (x, y) ∈ (D ×ˢ D).image cross :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
  have hh := hv _ hz (by simp [cross, h₁, h₂, mul_comm, mul_left_comm, mul_assoc])
  have hh' : u y • (x - t • y) = 0 := by
    simpa [cross, smul_sub, smul_smul, h₁, mul_comm] using hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_left hzero)
end Birch1090
namespace Maple
variable {α ι : Type*}
def word (f : α → ℝ) (u : ι → α) : ι → ℝ := f ∘ u
def param (f : α → ℝ) (l : ι → Option α) (t : ℝ) (i : ι) : ℝ :=
  match l i with
  | none => t
  | some a => f a

def realLine (f : α → ℝ) (l : ι → Option α) : ℝ →ᵃ[ℝ] (ι → ℝ) :=
  AffineMap.lineMap (param f l 0) (param f l 1)

lemma evalLine (f : α → ℝ) (l : ι → Option α) (t : ℝ) :
    realLine f l t = param f l t := by
  funext i
  cases h : l i <;> simp [realLine, AffineMap.lineMap_apply, param, Pi.smul_apply, vsub_eq_sub, vadd_eq_add, h]

lemma clean (f : α → ℝ) (l : ι → Option α)
    (hl : ∃ i, l i = none) (u : ι → α)
    (hu : word f u ∈ affineSpan ℝ (Set.range fun a : α => param f l (f a))) :
    ∃ a : α, word f u = param f l (f a) := by
  have hs : affineSpan ℝ (Set.range fun a : α => param f l (f a)) ≤
      AffineSubspace.map (realLine f l) (⊤ : AffineSubspace ℝ ℝ) := by
    apply affineSpan_le.mpr
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, by trivial, evalLine f l _⟩
  obtain ⟨t, _, ht⟩ := hs hu
  obtain ⟨i, hi⟩ := hl
  rw [evalLine] at ht
  have hval := congrFun ht i
  change param f l t i = f (u i) at hval
  simp [param, hi] at hval
  exact ⟨u i, ht.symm.trans (congrArg (param f l) hval)⟩

lemma collin (f : α → ℝ) (l : ι → Option α) :
    Collinear ℝ (Set.range fun a : α => param f l (f a)) := by
  apply (collinear_iff_exists_forall_eq_smul_vadd _).2
  refine ⟨param f l 0, param f l 1 - param f l 0, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, (evalLine f l (f a)).symm.trans (AffineMap.lineMap_apply _ _ _)⟩
end Maple
namespace Maple
open Combinatorics
variable {α ι : Type*}
lemma word_line (f : α → ℝ) (l : Line α ι) (a : α) :
    word f (l a) = param f l.idxFun (f a) := by
  funext i
  change f ((l.idxFun i).getD a) = _
  cases h : l.idxFun i <;> simp [param, h]

lemma word_inj (f : α → ℝ) (hf : Function.Injective f) :
    Function.Injective (word (ι := ι) f) := by
  intro a b hab
  funext i
  exact hf (congrFun hab i)

lemma projected {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : (ι → ℝ) →ₗ[ℝ] V) (f : α → ℝ) (l : Line α ι)
    (a₀ a₁ : α) (h₀ : f a₀ = 0) (h₁ : f a₁ = 1)
    (hP : ∀ u : ι → α, ∀ t : ℝ,
      P (word f u) - P (word f (l a₀)) = t • (P (word f (l a₁)) - P (word f (l a₀))) →
      word f u - word f (l a₀) = t • (word f (l a₁) - word f (l a₀))) :
    Collinear ℝ (Set.range fun a => P (word f (l a))) ∧
      ∀ u : ι → α, P (word f u) ∈ affineSpan ℝ (Set.range fun a => P (word f (l a))) →
        ∃ a : α, P (word f u) = P (word f (l a)) := by
  let g := param f l.idxFun
  have he (t : ℝ) : g t = t • (g 1 - g 0) + g 0 :=
    (evalLine f l.idxFun t).symm.trans (AffineMap.lineMap_apply _ _ _)
  have hw (a : α) : word f (l a) = g (f a) := word_line f l a
  constructor
  · apply (collinear_iff_exists_forall_eq_smul_vadd _).2
    refine ⟨P (g 0), P (g 1) - P (g 0), ?_⟩
    rintro _ ⟨a, rfl⟩
    refine ⟨f a, ?_⟩
    change P (word f (l a)) = f a • (P (g 1) - P (g 0)) + P (g 0)
    rw [hw, he (f a), map_add, map_smul, map_sub]
  intro u hu
  let T := P.toAffineMap.comp (realLine f l.idxFun)
  have hs : affineSpan ℝ (Set.range fun a => P (word f (l a))) ≤
      AffineSubspace.map T (⊤ : AffineSubspace ℝ ℝ) := by
    apply affineSpan_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨f a, by trivial, ?_⟩
    change P (realLine f l.idxFun (f a)) = P (word f (l a))
    rw [evalLine, word_line]
  obtain ⟨t, _, ht⟩ := hs hu
  change P (realLine f l.idxFun t) = P (word f u) at ht
  have ht' : P (g t) = P (word f u) := (congrArg P (evalLine f l.idxFun t).symm).trans ht
  rw [he t, map_add, map_smul, map_sub] at ht'
  have hu' := hP u t (by
    rw [hw, h₀, hw, h₁]
    exact sub_eq_iff_eq_add.mpr ht'.symm)
  rw [hw, h₀, hw, h₁] at hu'
  have heq : word f u = g t := (sub_eq_iff_eq_add.mp hu').trans (he t).symm
  obtain ⟨i, hi⟩ := l.proper
  have hv := congrFun heq i
  change f (u i) = param f l.idxFun t i at hv
  simp [param, hi] at hv
  exact ⟨u i, congrArg P (heq.trans ((congrArg g hv.symm).trans (hw (u i)).symm))⟩
end Maple
namespace Maple
open Combinatorics
theorem exact_size
    (proj : ∀ {ι : Type} (A : Finset (ι → ℝ)),
       ∃ P : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ t : ℝ,
        P c - P a = t • (P b - P a) → c - a = t • (b - a)) :
    ∀ (k : ℕ), 2 ≤ k → ∃ A : Finset (Fin 2 → ℝ), ∀ C : A → Fin 2,
      ∃ S : Finset (Fin 2 → ℝ), ∃ hSA : S ⊆ A,
        Collinear ℝ (S : Set (Fin 2 → ℝ)) ∧ S.card = k ∧
        (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set (Fin 2 → ℝ)) → y ∈ S) ∧
        ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  classical
  intro k hk
  obtain ⟨ι, fi, hj⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  letI : Fintype ι := Fintype.ofFinite ι
  let f : Fin k → ℝ := fun a => a.val
  let G := Finset.univ.image (word (ι := ι) f)
  have memG (u : ι → Fin k) : word f u ∈ G := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨P, hP⟩ := proj G
  let F (u : ι → Fin k) := P (word f u)
  have hF : Function.Injective F := by
    intro u v huv
    have h := hP _ (memG v) _ (memG v) _ (memG u) 0 (by change F u - F v = _; rw [huv]; simp)
    have : word f u = word f v := sub_eq_zero.mp (by simpa using h)
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      change (a.val : ℝ) = b.val at hab
      exact_mod_cast hab
    exact word_inj f hf this
  let A := Finset.univ.image F
  have memA (u : ι → Fin k) : F u ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨l, c, hc⟩ := hj (fun u => C ⟨F u, memA u⟩)
  let g (a : Fin k) := F (l a)
  let S := Finset.univ.image g
  have hS : (S : Set (Fin 2 → ℝ)) = Set.range g := by simp [S]
  have hSA : S ⊆ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact memA _
  let a₀ : Fin k := ⟨0, by omega⟩
  let a₁ : Fin k := ⟨1, by omega⟩
  have hp := projected P f l a₀ a₁ (by simp [f, a₀]) (by simp [f, a₁])
      (fun u t => hP _ (memG _) _ (memG _) _ (memG _) t)
  refine ⟨S, hSA, by simpa only [hS] using hp.1, ?_, ?_, c, ?_⟩
  · have hi : Function.Injective g := hF.comp (by intro a b hab; obtain ⟨i, hi⟩ := l.proper; have := congrFun hab i; change (l.idxFun i).getD a = (l.idxFun i).getD b at this; simpa [hi] using this)
    simp [S, Finset.card_image_of_injective _ hi]
  · intro y hy hys
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hS] at hys
    obtain ⟨a, ha⟩ := hp.2 u hys
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha.symm⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hc a
end Maple

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  intro k hk
  obtain ⟨A, hA⟩ := Maple.exact_size Birch1090.project k (by omega)
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨S, hSA, hcol, hcard, hfull, hmono⟩ := hA C
  exact ⟨S, hSA, hcol, hcard.ge, hfull, hmono⟩
