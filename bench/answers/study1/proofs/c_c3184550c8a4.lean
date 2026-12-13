import FormalConjectures.ErdosProblems.«818»
/-! A finite adjacent-rays proof of the logarithmic product-set bound. -/
open scoped Pointwise
open Finset
namespace Submission

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private def fiber (A : Finset F) (r : F) := A.filter (fun x => r * x ∈ A)

private theorem orderedSums {r : ℕ → F} {m : ℕ} (hr : StrictMonoOn r (Set.Iic m))
    {i j : ℕ} (hij : i < j) (hj : j < m) {x u y v : F}
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (h : x + u = y + v) :
    r i*x + r (i+1)*u < r j*y + r (j+1)*v := by
  calc
    r i*x + r (i+1)*u < r (i+1)*(x+u) := by
      nlinarith only [mul_pos (sub_pos.mpr (hr (show i ≤ m by omega) (show i+1 ≤ m by omega) (Nat.lt_succ_self i))) hx]
    _ ≤ r j*(y+v) := by
      rw [h]
      exact mul_le_mul_of_nonneg_right (hr.monotoneOn (show i+1 ≤ m by omega) (show j ≤ m by omega) hij) (by positivity)
    _ < r j*y + r (j+1)*v := by
      nlinarith only [mul_pos (sub_pos.mpr (hr (show j ≤ m by omega) (show j+1 ≤ m by omega) (Nat.lt_succ_self j))) hv]

/-- For any increasing list of slopes, the adjacent fiber products fit in the sumset square. -/
theorem adjacentRays (A : Finset F) (hA : ∀ x ∈ A, 0 < x)
    (r : ℕ → F) (m : ℕ) (hr : StrictMonoOn r (Set.Iic m)) :
    ∑ i ∈ range m, (A.filter (fun x => r i * x ∈ A)).card *
        (A.filter (fun u => r (i+1) * u ∈ A)).card ≤ (A+A).card ^ 2 := by
  let D := (range m).sigma (fun i => fiber A (r i) ×ˢ fiber A (r (i+1)))
  let f : (Σ _ : ℕ, F × F) → F × F :=
    fun ⟨i,x,u⟩ => (x+u, r i*x + r (i+1)*u)
  have bound : D.card ≤ ((A+A) ×ˢ (A+A)).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨i,x,u⟩ h
      change Sigma.mk i (x,u) ∈ D at h
      simp only [D, Finset.mem_sigma, Finset.mem_product, fiber, Finset.mem_filter] at h
      exact Finset.mem_product.mpr ⟨Finset.add_mem_add h.2.1.1 h.2.2.1,
        Finset.add_mem_add h.2.1.2 h.2.2.2⟩
    · rintro ⟨i,x,u⟩ hi ⟨j,y,v⟩ hj he
      change Sigma.mk i (x,u) ∈ D at hi
      change Sigma.mk j (y,v) ∈ D at hj
      simp only [D, Finset.mem_sigma, Finset.mem_product, fiber, Finset.mem_filter] at hi hj
      have h1 : x + u = y + v := congrArg Prod.fst he
      have h2 : r i*x + r (i+1)*u = r j*y + r (j+1)*v := congrArg Prod.snd he
      have ii := Finset.mem_range.mp hi.1
      have jj := Finset.mem_range.mp hj.1
      obtain hlt | rfl | hgt := lt_trichotomy i j
      · exact ((orderedSums hr hlt jj (hA _ hi.2.1.1) (hA _ hj.2.1.1)
          (hA _ hj.2.2.1) h1).ne h2).elim
      · have hz : (r (i+1)-r i)*(u-v) = 0 := by linear_combination h2 - r i * h1
        have hu := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (hr (show i ≤ m by omega) (show i+1 ≤ m by omega) (Nat.lt_succ_self i)).ne')
        have huv : u = v := sub_eq_zero.mp hu
        have hxy : x = y := by linarith only [h1, huv]
        rw [hxy, huv]
      · exact ((orderedSums hr hgt ii (hA _ hj.2.1.1) (hA _ hi.2.1.1)
          (hA _ hi.2.2.1) h1.symm).ne h2.symm).elim
  simpa [D, Finset.card_sigma, fiber, pow_two] using bound


private theorem threshold (A S : Finset F) (hA : ∀ x ∈ A, 0 < x)
    (t : ℕ) (ht : ∀ r ∈ S, t ≤ (fiber A r).card) :
    S.card * t^2 ≤ 2*(A+A).card^2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨v,hv⟩ := hs
  have hS := Finset.card_pos.mpr ⟨v,hv⟩
  let m := S.card - 1
  have hm : m+1 = S.card := by dsimp [m]; omega
  let r (i : ℕ) : F := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have mem (i : ℕ) (hi : i ≤ m) : r i ∈ S := by
    have hi' : i < S.card := by omega
    simpa only [r, dif_pos hi'] using S.orderEmbOfFin_mem rfl (⟨i,hi'⟩ : Fin S.card)
  have mono : StrictMonoOn r (Set.Iic m) := by
    intro i hi j hj hij
    change i ≤ m at hi
    change j ≤ m at hj
    have hi' : i < S.card := by omega
    have hj' : j < S.card := by omega
    simp only [r, dif_pos hi', dif_pos hj']
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,hi'⟩ : Fin S.card) < ⟨j,hj'⟩ from hij)
  have hfirst : m * t^2 ≤ (A+A).card^2 := by
    apply le_trans _ (adjacentRays A hA r m mono)
    calc
      _ = ∑ _i ∈ range m, t*t := by simp [pow_two]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        exact Nat.mul_le_mul (ht _ (mem i (by omega))) (ht _ (mem (i+1) (by omega)))
  have ha : t ≤ A.card := (ht _ hv).trans (Finset.card_filter_le ..)
  have hb : A.card ≤ (A+A).card := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a,ha'⟩
    · simp
    apply Finset.card_le_card_of_injOn (fun x : F => x+a)
    · exact fun x hx => Finset.add_mem_add hx ha'
    · intro x hx y hy eq
      exact add_right_cancel eq
  have hend := Nat.pow_le_pow_left (ha.trans hb) 2
  rw [← hm, Nat.succ_mul]
  omega

theorem slopeEnergy (A : Finset F) (hA : ∀ x ∈ A, 0 < x) :
    (∑ r ∈ A/A, (fiber A r).card ^ 2) ≤
      (Nat.log 2 A.card + 1) * (8*(A+A).card^2) := by
  classical
  let w (r : F) := (fiber A r).card
  let j (r : F) := Nat.log 2 (w r)
  let k := Nat.log 2 A.card + 1
  have hj (r : F) (_hr : r ∈ A/A) : j r ∈ range k := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_filter_le ..))
  have positive (r : F) (hr : r ∈ A/A) : 0 < w r := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_div.mp hr
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, by simpa [(hA _ hb).ne'] using ha⟩⟩
  change (∑ r ∈ A/A, w r ^ 2) ≤ k * _
  rw [← Finset.sum_fiberwise_of_maps_to hj]
  calc
    _ ≤ ∑ _i ∈ range k, 8 * (A+A).card^2 := by
      apply sum_le_sum
      intro i hi
      let S := (A/A).filter fun r => j r = i
      have hl (r : F) (hr : r ∈ S) : 2^i ≤ w r := by
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hr
        rw [← he]
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (positive r hm))
      have hu (r : F) (hr : r ∈ S) : w r ≤ 2^i * 2 := by
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hr
        rw [← he, ← pow_succ]
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w r)).le
      calc
        _ ≤ ∑ _r ∈ S, (2^i * 2)^2 := sum_le_sum fun r hr => Nat.pow_le_pow_left (hu r hr) 2
        _ = 4 * (S.card * (2^i)^2) := by simp; ring
        _ ≤ 4 * (2*(A+A).card^2) := Nat.mul_le_mul_left _ (threshold A S hA (2^i) hl)
        _ = _ := by ring
    _ = _ := by simp [k]

private def pf (A : Finset F) (p : F) := A.filter (fun a => p / a ∈ A)

theorem energyTransfer (A : Finset F) (hA : ∀ x ∈ A, 0 < x) :
    A.card ^ 4 ≤ (A*A).card * ∑ r ∈ A/A, (fiber A r).card ^ 2 := by
  classical
  have mass : (A ×ˢ A).card ≤ ((A*A).sigma (pf A)).card := by
    apply Finset.card_le_card_of_injOn (fun q : F × F => Sigma.mk (q.1*q.2) q.1)
    · rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      have hn := (hA a ha).ne'
      exact Finset.mem_sigma.mpr ⟨Finset.mul_mem_mul ha hb,
        Finset.mem_filter.mpr ⟨ha, by simpa [mul_div_cancel_left₀, hn] using hb⟩⟩
    · rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
      have hac : a = c := congrArg (fun s : Σ _ : F, F => s.2) he
      subst c
      have hp : a*b = a*d := congrArg Sigma.fst he
      exact Prod.ext rfl (mul_left_cancel₀ (hA _ (Finset.mem_product.mp h).1).ne' hp)
  have inj : ((A*A).sigma (fun p => pf A p ×ˢ pf A p)).card ≤
      ((A/A).sigma (fun r => fiber A r ×ˢ fiber A r)).card := by
    apply Finset.card_le_card_of_injOn (fun s : Σ _ : F, F × F =>
      Sigma.mk (s.1 / s.2.1 / s.2.2) s.2)
    · rintro ⟨p,a,d⟩ h
      change (Sigma.mk p (a,d) : Σ _ : F, F × F) ∈ (A*A).sigma (fun q => pf A q ×ˢ pf A q) at h
      simp only [Finset.mem_sigma, Finset.mem_product, pf, Finset.mem_filter] at h
      obtain ⟨_, ⟨ha,hpa⟩, hd,hpd⟩ := h
      have h1 := (hA a ha).ne'
      have h2 := (hA d hd).ne'
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.div_mem_div hpa hd, Finset.mem_product.mpr ⟨?_,?_⟩⟩
      · apply Finset.mem_filter.mpr
        refine ⟨ha, ?_⟩
        change (p / a / d) * a ∈ A
        rwa [show (p / a / d) * a = p / d by field_simp <;> ring]
      · apply Finset.mem_filter.mpr
        refine ⟨hd, ?_⟩
        change (p / a / d) * d ∈ A
        simpa only [div_mul_cancel₀ _ h2] using hpa
    · rintro ⟨p,a,d⟩ h ⟨q,b,e⟩ h' he
      have hab : (a,d) = (b,e) := congrArg (fun s : Σ _ : F, F × F => s.2) he
      cases hab
      have he' : p/a/d = q/a/d := congrArg Sigma.fst he
      change (Sigma.mk p (a,d) : Σ _ : F, F × F) ∈ (A*A).sigma (fun q => pf A q ×ˢ pf A q) at h
      simp only [Finset.mem_sigma, Finset.mem_product, pf, Finset.mem_filter] at h
      have h1 := (hA _ h.2.1.1).ne'
      have h2 := (hA _ h.2.2.1).ne'
      have hpq : p = q := by simpa [h1, h2] using (congrArg (fun z : F => z*d*a) he')
      subst q
      rfl
  simp only [Finset.card_sigma, Finset.card_product] at mass inj
  have mass' : A.card^2 ≤ ∑ p ∈ A*A, (pf A p).card := by simpa only [pow_two] using mass
  calc
    A.card ^ 4 = (A.card ^ 2)^2 := by ring
    _ ≤ (∑ p ∈ A*A, (pf A p).card)^2 := Nat.pow_le_pow_left mass' 2
    _ ≤ (A*A).card * ∑ p ∈ A*A, (pf A p).card ^ 2 := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq (A*A) (fun _ => (1 : ℕ))
        (fun p => (pf A p).card))
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [pow_two] using inj)

private theorem positiveModel (A : Finset F) (hn : 2 ≤ A.card) :
    ∃ B : Finset F, (∀ x ∈ B, 0 < x) ∧ A.card ≤ 3*B.card ∧ B.card ≤ A.card ∧
      (B+B).card ≤ (A+A).card ∧ (B*B).card ≤ (A*A).card := by
  classical
  let P := A.filter (fun x => 0 < x)
  let M := A.filter (fun x => x < 0)
  have hsub : A ⊆ insert 0 (P ∪ M) := by
    intro x hx
    obtain h | rfl | h := lt_trichotomy x 0
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  have hsize := (card_le_card hsub).trans (Finset.card_insert_le ..)
  have hun := Finset.card_union_le P M
  obtain ⟨D,s,hs,hD,hnD,hpos⟩ : ∃ (D : Finset F) (s : F), s ≠ 0 ∧ D ⊆ A ∧
      A.card ≤ 3*D.card ∧ ∀ x ∈ D, 0 < s*(x:F) := by
    rcases le_total P.card M.card with hp | hm
    · refine ⟨M,-1,by norm_num,Finset.filter_subset ..,by omega,?_⟩
      intro x hx
      have hh : x < 0 := (mem_filter.mp hx).2
      simpa using (show (x:F) < 0 by exact_mod_cast hh)
    · refine ⟨P,1,by norm_num,Finset.filter_subset ..,by omega,?_⟩
      intro x hx
      have hh : 0 < x := (mem_filter.mp hx).2
      simpa using (show 0 < (x:F) by exact_mod_cast hh)
  let f (x : F) := s*(x:F)
  let B := D.image f
  have hf : Function.Injective f := by
    intro x y eq
    exact mul_left_cancel₀ hs eq
  have hc : B.card = D.card := Finset.card_image_of_injective _ hf
  refine ⟨B, ?_, by omega, hc.le.trans (card_le_card hD), ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hpos a ha
  · apply le_trans _ (Finset.card_image_le (s := A+A) (f := f))
    apply card_le_card
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a+b, Finset.add_mem_add (hD ha) (hD hb), by simp [f,mul_add]⟩
  · let g (x : F) := s^2 * (x:F)
    apply le_trans _ (Finset.card_image_le (s := A*A) (f := g))
    apply card_le_card
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_mul.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a*b, Finset.mul_mem_mul (hD ha) (hD hb), by dsimp [f,g]; ring⟩

theorem orderedFieldBound (K : ℝ) (hK : 0 < K) (A : Finset F)
    (hn : 2 ≤ A.card) (hsum : ((A+A).card : ℝ) ≤ K*A.card) :
    (Real.log 2 / (1296*K^2)) * (A.card:ℝ)^2 / Real.log A.card ≤ (A*A).card := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B,hB,hsize,hBA,hS,hP⟩ := positiveModel A hn
  have hn' : (2:ℝ) ≤ A.card := by exact_mod_cast hn
  have hn0 : (0:ℝ) < A.card := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hn'
  have hlog' : 0 < Real.log A.card := hL.trans_le hlog
  have hnat := Nat.pow_log_le_self 2 (show A.card ≠ 0 by omega)
  have hpow : (2:ℝ) ^ (Nat.log 2 A.card) ≤ A.card := by exact_mod_cast hnat
  have hlogpow := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlogpow
  have hmono : (Nat.log 2 B.card : ℝ) ≤ (Nat.log 2 A.card : ℝ) := by
    exact_mod_cast Nat.log_mono_right (b := 2) hBA
  have hk : (Nat.log 2 B.card : ℝ) + 1 ≤ 2 * Real.log A.card / Real.log 2 := by
    apply (le_div_iff₀ hL).mpr
    nlinarith only [hlogpow, hlog, mul_le_mul_of_nonneg_right hmono hL.le]
  have henergy := (energyTransfer B hB).trans (Nat.mul_le_mul_left _ (slopeEnergy B hB))
  have he : (B.card:ℝ)^4 ≤ ((B*B).card:ℝ) *
      (((Nat.log 2 B.card:ℝ)+1) * (8 * ((B+B).card:ℝ)^2)) := by exact_mod_cast henergy
  have hp : ((B*B).card:ℝ) ≤ (A*A).card := by exact_mod_cast hP
  have hs : ((B+B).card:ℝ) ≤ K*A.card := (show ((B+B).card:ℝ) ≤ (A+A).card by exact_mod_cast hS).trans hsum
  have hnB : (A.card:ℝ) ≤ 3*B.card := by exact_mod_cast hsize
  have hh : (A.card:ℝ)^4 ≤ 81 * (((A*A).card:ℝ) *
      ((2 * Real.log A.card / Real.log 2) * (8 * (K*A.card)^2))) := calc
    _ ≤ (3*(B.card:ℝ))^4 := by gcongr
    _ = 81 * (B.card:ℝ)^4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply he.trans
      gcongr
  apply (div_le_iff₀ hlog').mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn0)).mp
  have hh' := (le_div_iff₀ hL).mp (show (A.card:ℝ)^4 ≤
      (81 * (((A*A).card:ℝ) * ((2 * Real.log A.card) * (8 * (K*A.card)^2)))) / Real.log 2 by
        calc
          _ ≤ _ := hh
          _ = _ := by simp only [div_eq_mul_inv]; ring)
  nlinarith only [hh']

theorem signedSolymosi : type_of% @Erdos818.erdos_818.variants.solymosi := by
  intro K hK
  refine ⟨Real.log 2 / (1296*K^2), by positivity, ?_⟩
  intro A hn hs
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  have hc (S : Finset ℤ) : (S.image f).card = S.card := card_image_of_injective _ hf
  have hadd : (A+A).image f = A.image f + A.image f := by
    ext t
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(map_add f x y).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,map_add f x y⟩
  have hmul : (A*A).image f = A.image f * A.image f := by
    ext t
    simp only [Finset.mem_image, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨x,hx,y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(map_mul f x y).symm⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,map_mul f x y⟩
  simpa only [← hmul, hc] using orderedFieldBound K hK (A.image f)
    (by simpa only [hc] using hn) (by simpa only [← hadd, hc] using hs)

theorem result : type_of% @Erdos818.erdos_818 := by
  intro K hK
  obtain ⟨c,hc,h⟩ := signedSolymosi K hK
  exact ⟨1, zero_lt_one, c, hc, by simpa only [Real.rpow_one] using h⟩

end Submission
