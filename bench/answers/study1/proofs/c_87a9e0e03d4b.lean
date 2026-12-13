import FormalConjectures.ErdosProblems.«1090»

namespace Erdos1090.RationalProjection
open scoped BigOperators

variable {ι : Type*} [Fintype ι]
abbrev Word (ι : Type*) := ι → ℚ
def mass (w : Word ι) : ℚ := ∑ i, w i
noncomputable def picture (E : Word ι →ₗ[ℚ] ℝ) (w : Word ι) : Fin 2 → ℝ :=
  ![(mass w : ℝ), E w]

theorem reflect (E : Word ι →ₗ[ℚ] ℝ) (hinj : Function.Injective E)
    (a d w : Word ι) (hd : mass d ≠ 0) (t : ℝ)
    (h : picture E w = picture E a + t • picture E d) :
    ∃ s : ℚ, (s : ℝ) = t ∧ w = a + s • d := by
  have hx : (mass w : ℝ) = (mass a : ℝ) + t * (mass d : ℝ) := congrFun h 0
  have hy : E w = E a + t * E d := congrFun h 1
  let s := (mass w - mass a) / mass d
  have hden : (mass d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hs : (s : ℝ) = t := by
    dsimp only [s]
    push_cast
    apply (div_eq_iff hden).mpr
    linarith
  refine ⟨s, hs, hinj ?_⟩
  rw [map_add, map_smul]
  simpa only [Rat.smul_def, hs] using hy

theorem exact_word (E : Word ι →ₗ[ℚ] ℝ) (hinj : Function.Injective E)
    {k : ℕ} (p : ι → Option (Fin k)) (j : ι) (hj : p j = none)
    (w : ι → Fin k)
    (a : Word ι := fun i => ((p i).map (fun z => (z.val : ℚ))).getD 0)
    (d : Word ι := fun i => if (p i).isNone then 1 else 0)
    (ha : ∀ i, a i = ((p i).map (fun z => (z.val : ℚ))).getD 0)
    (hd : ∀ i, d i = if (p i).isNone then 1 else 0)
    (hpos : mass d ≠ 0) (t : ℝ)
    (h : picture E (fun i => ((w i).val : ℚ)) = picture E a + t • picture E d) :
    ∀ i, w i = (p i).getD (w j) := by
  obtain ⟨s, _, hs⟩ := reflect E hinj a d _ hpos t h
  have hj' := congrFun hs j
  change ((w j).val : ℚ) = a j + s * d j at hj'
  rw [ha, hd, hj] at hj'
  simp at hj'
  intro i
  have hi := congrFun hs i
  change ((w i).val : ℚ) = a i + s * d i at hi
  rw [ha, hd] at hi
  cases hp : p i with
  | none =>
    simp [hp] at hi ⊢
    apply Fin.ext
    exact_mod_cast (hi.trans hj'.symm)
  | some v =>
    simp [hp] at hi ⊢
    apply Fin.ext
    exact_mod_cast hi

noncomputable def picLin (E : Word ι →ₗ[ℚ] ℝ) : Word ι →ₗ[ℚ] (Fin 2 → ℝ) where
  toFun := picture E
  map_add' x y := by
    ext i
    fin_cases i <;> simp [picture, mass, Finset.sum_add_distrib]
  map_smul' c w := by
    ext i
    fin_cases i <;> simp [picture, mass, Finset.mul_sum, Rat.smul_def, smul_eq_mul]

def digits {k : ℕ} (w : ι → Fin k) : Word ι := fun i => (w i).val
def fill {k : ℕ} (p : ι → Option (Fin k)) (z : Fin k) := fun i => (p i).getD z
def origin {k : ℕ} (p : ι → Option (Fin k)) : Word ι := fun i =>
  ((p i).map (fun z => (z.val : ℚ))).getD 0
def dir {k : ℕ} (p : ι → Option (Fin k)) : Word ι := fun i => if (p i).isNone then 1 else 0

theorem pattern_affine {k : ℕ} (p : ι → Option (Fin k)) (z : Fin k) :
    digits (fill p z) = origin p + (z.val : ℚ) • dir p := by
  ext i
  cases h : p i <;> simp [digits, fill, origin, dir, h]

theorem dir_nonzero {k : ℕ} (p : ι → Option (Fin k)) (j : ι) (hj : p j = none) :
    mass (dir p) ≠ 0 := by
  apply ne_of_gt
  exact Finset.sum_pos' (fun i _ => by unfold dir; split <;> norm_num)
    ⟨j, Finset.mem_univ _, by simp [dir, hj]⟩

abbrev Plane := Fin 2 → ℝ

def flat (a d : Plane) : AffineSubspace ℝ Plane where
  carrier := {x | ∃ t : ℝ, x = a + t • d}
  smul_vsub_vadd_mem' := by
    intro c x y z hx hy hz
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    obtain ⟨t, rfl⟩ := hz
    refine ⟨c * (r - s) + t, ?_⟩
    ext i
    change c * ((a i + r * d i) - (a i + s * d i)) + (a i + t * d i) =
      a i + (c * (r - s) + t) * d i
    ring

noncomputable def point {k : ℕ} (E : Word ι →ₗ[ℚ] ℝ) (w : ι → Fin k) : Plane :=
  picture E (digits w)

theorem point_inj {k : ℕ} (E : Word ι →ₗ[ℚ] ℝ) (hE : Function.Injective E) :
    Function.Injective (point (k := k) E) := by
  intro x y h
  have hxy : E (digits x) = E (digits y) := congrFun h 1
  funext i
  apply Fin.ext
  have he : ((x i).val : ℚ) = ((y i).val : ℚ) := congrFun (hE hxy) i
  exact_mod_cast he

theorem point_fill {k : ℕ} (E : Word ι →ₗ[ℚ] ℝ) (p : ι → Option (Fin k)) (z : Fin k) :
    point E (fill p z) = picture E (origin p) + (z.val : ℝ) • picture E (dir p) := by
  change picLin E (digits (fill p z)) = _
  rw [pattern_affine, map_add, map_smul]
  ext i
  simp [picLin, Rat.smul_def]

open scoped Classical in
theorem geom {k : ℕ} (E : Word ι →ₗ[ℚ] ℝ) (hE : Function.Injective E)
    (p : ι → Option (Fin k)) (j : ι) (hj : p j = none) :
    let A := Finset.univ.image (point (k := k) E)
    let S := Finset.univ.image (fun z => point E (fill p z))
    S ⊆ A ∧ Collinear ℝ (S : Set Plane) ∧ S.card = k ∧
      ∀ y ∈ A, y ∈ affineSpan ℝ (S : Set Plane) → y ∈ S := by
  classical
  intro A S
  have hflat : (S : Set Plane) ⊆ flat (picture E (origin p)) (picture E (dir p)) := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(z.val : ℝ), point_fill E p z⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨picture E (origin p), picture E (dir p), ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := hflat hx
    exact ⟨t, by simpa only [vadd_eq_add, add_comm (t • _)] using ht⟩
  · have hh : Function.Injective (fun z => point E (fill p z)) := by
      intro z z' h
      have he := congrFun (point_inj E hE h) j
      simpa [fill, hj] using he
    simp [S, Finset.card_image_of_injective _ hh]
  · intro y hy hspan
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht⟩ := (affineSpan_le.mpr hflat) hspan
    have he := exact_word E hE p j hj w (origin p) (dir p) (fun _ => rfl) (fun _ => rfl)
      (dir_nonzero p j hj) t ht
    exact Finset.mem_image.mpr ⟨w j, Finset.mem_univ _, congrArg (point E) (funext he).symm⟩
theorem from_patterns {k : ℕ} (E : Word ι →ₗ[ℚ] ℝ) (hE : Function.Injective E)
    (ram : ∀ col : (ι → Fin k) → Fin 2,
      ∃ (p : ι → Option (Fin k)) (j : ι), p j = none ∧
        ∃ c, ∀ z, col (fill p z) = c) :
    ∃ A : Finset Plane, ∀ C : A → Fin 2,
      ∃ (S : Finset Plane) (hSA : S ⊆ A),
        Collinear ℝ (S : Set Plane) ∧ S.card ≥ k ∧
        (∀ y ∈ A, y ∈ affineSpan ℝ (S : Set Plane) → y ∈ S) ∧
        ∃ c, ∀ x (hx : x ∈ S), C ⟨x, hSA hx⟩ = c := by
  classical
  let A := Finset.univ.image (point (k := k) E)
  refine ⟨A, ?_⟩
  intro C
  let col (w : ι → Fin k) : Fin 2 := C ⟨point E w, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨p, j, hj, c, hc⟩ := ram col
  obtain ⟨hsub, hline, hsize, hclosed⟩ := geom E hE p j hj
  refine ⟨_, hsub, hline, hsize.ge, hclosed, c, ?_⟩
  intro x hx
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
  exact hc z

theorem encoder (I : Type) [Fintype I] :
    ∃ E : Word I →ₗ[ℚ] ℝ, Function.Injective E := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let J := Module.Free.ChooseBasisIndex ℚ ℝ
  have hb : Cardinal.mk J = Module.rank ℚ ℝ := by simpa [J] using b.mk_eq_rank
  have hj : Cardinal.mk I ≤ Cardinal.mk J := by
    rw [hb, Real.rank_rat_real, Cardinal.mk_fintype]
    exact (Cardinal.nat_lt_continuum _).le
  obtain ⟨e⟩ : Nonempty (I ↪ J) := by first | exact hj | exact? 
  let v : I → ℝ := fun i => b (e i)
  have hv : LinearIndependent ℚ v := b.linearIndependent.comp e e.injective
  let E : Word I →ₗ[ℚ] ℝ :=
    { toFun := fun w => ∑ i, w i • v i
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c w; simp [Finset.smul_sum, smul_smul] }
  refine ⟨E, ?_⟩
  intro x y hxy
  have hz : E (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have he := Fintype.linearIndependent_iff.mp hv (x-y) hz
  exact sub_eq_zero.mp (funext he)

end Erdos1090.RationalProjection

open Erdos1090.RationalProjection in
theorem Submission.result : type_of% @Erdos1090.erdos_1090 := by
  classical
  intro k hk
  obtain ⟨ι, hi, hram⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  letI := Fintype.ofFinite ι
  obtain ⟨E, hE⟩ := encoder ι
  apply from_patterns E hE
  intro col
  obtain ⟨l, c, hc⟩ := hram col
  obtain ⟨j, hj⟩ := l.proper
  refine ⟨l.idxFun, j, hj, c, ?_⟩
  intro z
  first
  | exact hc z
  | have he : fill l.idxFun z = l z := by
      funext i
      cases hp : l.idxFun i <;> simp [fill, Combinatorics.Line.apply_def, hp]
    rw [he]
    exact hc z
