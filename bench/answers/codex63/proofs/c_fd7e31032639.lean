import FormalConjectures.ErdosProblems.«1090»
/-! A planar projection of a finite Hales-Jewett grid. -/

noncomputable section
namespace Grid1090

theorem separate {ι : Type} (s : Finset (ι → ℝ)) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ s, f x = 0 → x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases ha : a = 0
    · refine ⟨f, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fun _ => ha
      exact hf x hx
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    let g : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    obtain ⟨t, ht⟩ := ((insert a s).image (fun x => -(f x) / g x)).exists_notMem
    refine ⟨f + t • g, ?_⟩
    intro x hx h
    change f x + t * g x = 0 at h
    have gx : g x = 0 := by
      by_contra hn
      apply ht
      refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
      apply (div_eq_iff hn).mpr
      linarith
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (hi gx).elim
    · exact hf x hx (by simpa [gx] using h)

theorem project {ι : Type} (s : Finset (ι → ℝ)) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ∀ x ∈ s, ∀ d ∈ s, d ≠ 0 → ∀ t : ℝ, P x = t • P d → x = t • d := by
  classical
  obtain ⟨f,hf⟩ := separate s
  obtain ⟨g,hg⟩ := separate ((s ×ˢ s).image fun p => p.1 - (f p.1 / f p.2) • p.2)
  refine ⟨LinearMap.pi ![f,g], ?_⟩
  intro x hx d hd hne t h
  have e : f x = t * f d := congrFun h 0
  have e' : g x = t * g d := congrFun h 1
  have r : f x / f d = t := (div_eq_iff (fun hz => hne (hf d hd hz))).mpr e
  apply sub_eq_zero.mp
  apply hg
  · exact Finset.mem_image.mpr ⟨(x,d), Finset.mem_product.mpr ⟨hx,hd⟩, by simp [r]⟩
  · simp [e']

end Grid1090

open Grid1090

theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨ι, hi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let E : (ι → Fin k) → ι → ℝ := fun w i => (w i).val
  let D := Finset.univ.image (fun p : (ι → Fin k) × (ι → Fin k) => E p.1 - E p.2)
  have hD (w z : ι → Fin k) : E w - E z ∈ D :=
    Finset.mem_image.mpr ⟨(w,z), Finset.mem_univ _, rfl⟩
  obtain ⟨P,hP⟩ := project D
  let F := fun w : ι → Fin k => P (E w)
  let A := Finset.univ.image F
  have hA (w : ι → Fin k) : F w ∈ A := Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  refine ⟨A, ?_⟩
  intro C
  obtain ⟨l, c, hc⟩ := hj (fun w => C ⟨F w, hA w⟩)
  obtain ⟨j,hjvar⟩ := l.proper
  let o : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  let b := E (l o)
  let d := E (l u) - b
  have bj : b j = 0 := by simp [b,E,hjvar,o]
  have dj : d j = 1 := by simp [d,bj,E,hjvar,u]
  have nd : d ≠ 0 := by
    intro h
    simp [h] at dj
  have along (a : Fin k) : E (l a) - b = (a.val : ℝ) • d := by
    funext i
    cases h : l.idxFun i <;> simp [d,b,E,h,o,u]
  have projected (a : Fin k) : F (l a) - P b = (a.val : ℝ) • P d := by
    unfold F
    rw [← map_sub, along, map_smul]
  have liftLine (w : ι → Fin k) (t : ℝ) (ht : F w - P b = t • P d) :
      (↑(w j).val : ℝ) = t := by
    have hw : E w - b = t • d := by
      apply hP _ (hD w (l o)) _ (hD (l u) (l o)) nd t
      rw [map_sub]
      exact ht
    have hwj := congrFun hw j
    simp only [Pi.sub_apply, bj, sub_zero, Pi.smul_apply, dj, smul_eq_mul, mul_one] at hwj
    exact hwj
  let G : Fin k → Fin 2 → ℝ := fun a => F (l a)
  have hG : Function.Injective G := by
    intro x y h
    have eq : F (l x) = F (l y) := h
    have H := liftLine (l x) y.val (by rw [eq, projected])
    rw [l.apply_none x j hjvar] at H
    exact Fin.ext (Nat.cast_injective (R := ℝ) H)
  let S := Finset.univ.image G
  have sub : S ⊆ A := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hA (l a)
  have line (x) (hx : x ∈ S) : ∃ t : ℝ, x - P b = t • P d := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a.val, projected a⟩
  refine ⟨S, sub, ?_, ?_, ?_, ?_⟩
  · apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨P b, P d, ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := line x hx
    exact ⟨t, by rw [vadd_eq_add]; exact sub_eq_iff_eq_add.mp ht⟩
  · unfold S
    rw [Finset.card_image_of_injective _ hG, Finset.card_univ, Fintype.card_fin]
  · have hspan : affineSpan ℝ (S : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' (P b) (Submodule.span ℝ {P d}) := by
      apply affineSpan_le.mpr
      intro x hx
      obtain ⟨t, ht⟩ := line x hx
      apply AffineSubspace.mem_mk'.mpr
      rw [vsub_eq_sub]
      exact Submodule.mem_span_singleton.mpr ⟨t, ht.symm⟩
    intro y hy hys
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    have hw := AffineSubspace.mem_mk'.mp (hspan hys)
    rw [vsub_eq_sub, Submodule.mem_span_singleton] at hw
    obtain ⟨t, ht⟩ := hw
    have et := liftLine w t ht.symm
    refine Finset.mem_image.mpr ⟨w j, Finset.mem_univ _, ?_⟩
    change F (l (w j)) = F w
    have he : F (l (w j)) - P b = F w - P b := by rw [projected, et, ht]
    exact sub_left_inj.mp he
  · refine ⟨c, ?_⟩
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc a

end
