import FormalConjectures.ErdosProblems.«1090»
/-! # A planar realization of Hales–Jewett lines -/
namespace WordPlane
open scoped BigOperators
variable {I : Type} [Fintype I]
local notation "V" => (I → ℚ)
local notation "P" => (Fin 2 → ℝ)
private def mass (x : V) : ℚ := ∑ i, x i
private noncomputable def point (e : V →ₗ[ℚ] ℝ) (x : V) : P :=
  ![(mass x : ℝ), e x]

private theorem mass_addmul (a b : V) (q : ℚ) :
    mass (q • b + a) = q * mass b + mass a := by
  simp [mass, Finset.sum_add_distrib, Finset.mul_sum]

private theorem onLine (e : V →ₗ[ℚ] ℝ) (a b : V) (q : ℚ) :
    point e (q • b + a) = (q : ℝ) • point e b + point e a := by
  ext j
  fin_cases j
  · change (mass (q • b + a) : ℝ) = (q : ℝ) * (mass b : ℝ) + (mass a : ℝ)
    rw [mass_addmul]
    norm_cast
  · change e (q • b + a) = (q : ℝ) * e b + e a
    rw [map_add, map_smul, Rat.smul_def]

private theorem reflectLine (e : V →ₗ[ℚ] ℝ) (he : Function.Injective e)
    (a b x : V) (hb : mass b ≠ 0) (r : ℝ)
    (h : point e x = r • point e b + point e a) :
    ∃ q : ℚ, x = q • b + a := by
  let q : ℚ := (mass x - mass a) / mass b
  have h0 := congrFun h 0
  change (mass x : ℝ) = r * (mass b : ℝ) + (mass a : ℝ) at h0
  have hq : (q : ℝ) = r := by
    dsimp [q]
    push_cast
    apply (div_eq_iff (by exact_mod_cast hb)).2
    linarith
  refine ⟨q, he ?_⟩
  have hp : point e x = point e (q • b + a) := by rw [onLine, hq, h]
  exact congrFun hp 1

private def digits {k : ℕ} (w : I → Fin k) : V := fun i => (w i).val

private theorem digits_inj {k : ℕ} : Function.Injective (digits (I := I) (k := k)) := by
  intro u v h
  funext i
  apply Fin.ext
  exact_mod_cast (show ((u i).val : ℚ) = (v i).val from congrFun h i)
private def origin {k : ℕ} (l : Combinatorics.Line (Fin k) I) : V :=
  fun i => ((l.idxFun i).elim 0 (fun d => (d.val : ℚ)))
private def direction {k : ℕ} (l : Combinatorics.Line (Fin k) I) : V :=
  fun i => if (l.idxFun i).isNone then 1 else 0

private theorem word_eq {k : ℕ} (l : Combinatorics.Line (Fin k) I) (d : Fin k) :
    digits (l d) = (d.val : ℚ) • direction l + origin l := by
  funext i
  change (((l.idxFun i).getD d).val : ℚ) =
    (d.val : ℚ) * direction l i + origin l i
  cases h : l.idxFun i <;> simp [direction, origin, h]

private theorem positive_mass {k : ℕ} (l : Combinatorics.Line (Fin k) I) :
    mass (direction l) ≠ 0 := by
  obtain ⟨j,hj⟩ := l.proper
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro i hi
    simp only [direction]
    split <;> norm_num
  · exact ⟨j, Finset.mem_univ _, by simp [direction, hj]⟩

private theorem recover {k : ℕ} (l : Combinatorics.Line (Fin k) I) (w : I → Fin k)
    (q : ℚ) (h : digits w = q • direction l + origin l) : ∃ d, w = l d := by
  obtain ⟨j,hj⟩ := l.proper
  have hj' := congrFun h j
  have hq : ((w j).val : ℚ) = q := by
    simpa [digits, direction, origin, hj] using hj'
  exact ⟨w j, digits_inj (by rw [word_eq, hq, h])⟩

private theorem line_inj {k : ℕ} (l : Combinatorics.Line (Fin k) I) :
    Function.Injective (fun d => l d) := by
  obtain ⟨j,hj⟩ := l.proper
  intro d d' h
  have he := congrFun h j
  change (l.idxFun j).getD d = (l.idxFun j).getD d' at he
  simpa [hj] using he

private theorem existsEmbedding : ∃ e : V →ₗ[ℚ] ℝ, Function.Injective e := by
  apply Module.Free.exists_linearMap_injective_of_rank_lt
  rw [Real.rank_rat_real, ← Module.finrank_eq_rank]
  exact Cardinal.nat_lt_continuum _

end WordPlane
open WordPlane in
theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨I, hI, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  obtain ⟨e,he⟩ := existsEmbedding (I := I)
  let f : (I → Fin k) → (Fin 2 → ℝ) := fun w => point e (digits w)
  have hf : Function.Injective f := by
    intro w u h
    exact digits_inj (he (congrFun h 1))
  let A := Finset.univ.image f
  have hA (w) : f w ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ w)
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨l,c,hc⟩ := hj (fun w => C ⟨f w, hA w⟩)
  let S := Finset.univ.image (fun d => f (l d))
  have hS : S ⊆ A := by
    intro p hp
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hp
    exact hA _
  let a := origin l
  let b := direction l
  have hp (d : Fin k) : f (l d) = (d.val : ℝ) • point e b + point e a := by
    change point e (digits (l d)) = _
    rw [word_eq, onLine, Rat.cast_natCast]
  have hparam (p) (hm : p ∈ S) : ∃ r : ℝ, p = r • point e b + point e a := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨d.val,hp d⟩
  refine ⟨S,hS,?_,?_,?_,c,?_⟩
  · exact (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨point e a, point e b, hparam⟩
  · have hcard := Finset.card_image_of_injective (Finset.univ : Finset (Fin k))
      (hf.comp (line_inj l))
    simpa [S, Function.comp_def] using hcard.ge
  · let L := AffineSubspace.mk' (point e a) (ℝ ∙ point e b)
    have hL : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤ L := by
      apply affineSpan_le.mpr
      intro p hm
      obtain ⟨r,hr⟩ := hparam p hm
      exact AffineSubspace.mem_mk'.2 (Submodule.mem_span_singleton.2
        ⟨r, by simp [hr, vsub_eq_sub]⟩)
    intro y hy hyspan
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (AffineSubspace.mem_mk'.1 (hL hyspan))
    have hr' : f w = r • point e b + point e a := by
      change r • point e b = f w - point e a at hr
      rw [hr]
      abel
    obtain ⟨q,hq⟩ := reflectLine e he a b (digits w) (positive_mass l) r hr'
    obtain ⟨d,rfl⟩ := recover l w q hq
    exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
  · intro x hx
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc d
