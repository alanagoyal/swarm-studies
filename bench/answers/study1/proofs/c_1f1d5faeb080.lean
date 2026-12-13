import FormalConjectures.ErdosProblems.«753»

/-! List-colouring square blocks and attaining the finite list chromatic number. -/
namespace Submission
theorem chooseInjectively {α : Type*} [DecidableEq α] (t : ℕ)
    (L : Fin t → Finset α) (h : ∀ v, t ≤ (L v).card) :
    ∃ f : Fin t → α, Function.Injective f ∧ ∀ v, f v ∈ L v := by
  classical
  induction t with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨f, hf, hmem⟩ := ih (fun i => L i.castSucc)
      (fun i => (Nat.le_succ t).trans (h i.castSucc))
    let used := Finset.univ.image f
    have hcard : used.card ≤ t := by
      simpa [used] using (show (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin t)).card from Finset.card_image_le)
    have hex : ∃ a ∈ L (Fin.last t), a ∉ used := by
      by_contra! hn
      have hs : L (Fin.last t) ⊆ used := fun a ha => hn a ha
      have := Finset.card_le_card hs
      have hh := h (Fin.last t)
      omega
    obtain ⟨a, ha, hnew⟩ := hex
    have hne (i : Fin t) : f i ≠ a := by
      rintro rfl
      exact hnew (Finset.mem_image_of_mem f (Finset.mem_univ i))
    refine ⟨Fin.lastCases a f, ?_, ?_⟩
    · intro i j
      revert j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · simp
        · intro heq
          have he : a = f l := by simpa using heq
          exact (hne l he.symm).elim
      · intro j
        refine Fin.lastCases ?_ (fun l => ?_) j
        · intro heq
          have he : f k = a := by simpa using heq
          exact (hne k he).elim
        · intro heq
          exact congrArg Fin.castSucc (hf (by simpa using heq))
    · exact Fin.lastCases (by simpa using ha) (fun i => by simpa using hmem i)
end Submission
namespace Submission
open SimpleGraph
def cliqueBlocks (t : ℕ) : SimpleGraph (Fin (t*t)) where
  Adj u v := u ≠ v ∧ u.val / t = v.val / t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def multipartiteBlocks (t : ℕ) : SimpleGraph (Fin (t*t)) where
  Adj u v := u.val / t ≠ v.val / t
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem cliqueBlocks_compl (t : ℕ) : (cliqueBlocks t)ᶜ = multipartiteBlocks t := by
  ext u v
  change (u ≠ v ∧ ¬(u ≠ v ∧ u.val / t = v.val / t)) ↔ u.val / t ≠ v.val / t
  constructor
  · exact fun ⟨hne, hn⟩ he => hn ⟨hne, he⟩
  · intro hn
    exact ⟨fun he => hn (congrArg (fun w : Fin (t*t) => w.val / t) he),
      fun he => hn he.2⟩
end Submission

namespace Submission
open SimpleGraph
theorem colourRows (t : ℕ) {α : Type*} [DecidableEq α]
    (L : Fin (t*t) → Finset α) (h : ∀ v, t ≤ (L v).card) :
    ∃ f : Fin (t*t) → α, (∀ v, f v ∈ L v) ∧
      ∀ ⦃u v⦄, (cliqueBlocks t).Adj u v → f u ≠ f v := by
  classical
  let e : Fin t × Fin t ≃ Fin (t*t) := finProdFinEquiv
  choose f hinj hmem using fun i : Fin t =>
    chooseInjectively t (fun j => L (e (i,j))) (fun j => h _)
  refine ⟨fun u => f (e.symm u).1 (e.symm u).2, ?_, ?_⟩
  · intro v
    simpa using hmem (e.symm v).1 (e.symm v).2
  · intro u v hadj heq
    have hfst : (e.symm u).1 = (e.symm v).1 := Fin.ext hadj.2
    change f (e.symm u).1 (e.symm u).2 = f (e.symm v).1 (e.symm v).2 at heq
    rw [hfst] at heq
    exact hadj.1 (e.symm.injective (Prod.ext hfst (hinj _ heq)))

theorem cliqueBlocks_isKChoosable (t : ℕ) : (cliqueBlocks t).IsKChoosable t := by
  classical
  repeat' intro
  rename_i L hL
  obtain ⟨f, hm, hp⟩ := colourRows t L (fun v => by have h := hL v; omega)
  exact ⟨⟨f, fun h => hp h⟩, hm⟩

theorem cliqueBlocks_listChromaticNumber_le (t : ℕ) :
    (cliqueBlocks t).listChromaticNumber ≤ t :=
  Nat.sInf_le (s := {k | (cliqueBlocks t).IsKChoosable k}) (cliqueBlocks_isKChoosable t)

theorem fin_isKChoosable (n : ℕ) (G : SimpleGraph (Fin n)) : G.IsKChoosable n := by
  classical
  repeat' intro
  rename_i L hL
  obtain ⟨f, hf, hm⟩ := chooseInjectively n L (fun v => by have h := hL v; omega)
  exact ⟨⟨f, fun h he => h.ne (hf he)⟩, hm⟩

theorem fin_listChromaticNumber_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.listChromaticNumber ≤ n :=
  Nat.sInf_le (s := {k | G.IsKChoosable k}) (fin_isKChoosable n G)

theorem fin_listChromaticNumber_attained (n : ℕ) (G : SimpleGraph (Fin n)) :
    G.IsKChoosable G.listChromaticNumber :=
  Nat.sInf_mem (s := {k | G.IsKChoosable k}) ⟨n, fin_isKChoosable n G⟩

end Submission

namespace Submission

/-- The integer certificate for t = 2^j disjoint t-cliques implies
the desired numerical counterexample for c = 1/(2d). -/
theorem certificate {d j S : ℕ} (hd : 0 < d)
    (hcert : (2*j+1)^d ≤ 2^j) (hS : S ≤ (2*j+1)*(2^j)) :
    (S : ℝ) ≤ (((2:ℝ)^j)^2) ^ (1/2 + 1/(2*(d:ℝ))) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let t : ℝ := (2:ℝ)^j
  have ht : 0 < t := by dsimp [t]; positivity
  have hcert' : ((2:ℝ)*j+1)^d ≤ t := by
    dsimp [t]
    exact_mod_cast hcert
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ ((2:ℝ)*j+1)^d)
    hcert' (by positivity : 0 ≤ (1:ℝ)/d)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hm
  have hp : (d:ℝ) * (1/(d:ℝ)) = 1 := by field_simp [ne_of_gt hd']
  rw [hp, Real.rpow_one] at hm
  have hs : (S:ℝ) ≤ ((2:ℝ)*j+1)*t := by dsimp [t]; exact_mod_cast hS
  change (S:ℝ) ≤ (t^2) ^ (1/2 + 1/(2*(d:ℝ)))
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have he : ((2:ℕ):ℝ) * (1/2 + 1/(2*(d:ℝ))) = 1/d + 1 := by
    field_simp [ne_of_gt hd']
    <;> ring
  rw [he, Real.rpow_add ht, Real.rpow_one]
  exact hs.trans (mul_le_mul_of_nonneg_right hm ht.le)


theorem chooseDegree {c : ℝ} (hc : 0 < c) :
    ∃ d : ℕ, 1 ≤ d ∧ 1 / (2 * (d : ℝ)) ≤ c := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2*c))
  have hp := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*c)).mp hm
  refine ⟨m+1, by omega, ?_⟩
  push_cast
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

theorem chooseIndex {d : ℕ} (hd : 1 ≤ d) :
    ∃ j : ℕ, 1 ≤ j ∧ (2*j+1)^d ≤ 2^j := by
  have hbound (m : ℕ) : 16*m*m+1 ≤ 2^(8*m) := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.mul_succ 8 m, pow_add]
      norm_num
      first
      | nlinarith [Nat.le_mul_self m]
      | cases m <;> simp only [Nat.succ_eq_add_one] at * <;> nlinarith
  have hdpos : 0 < d := hd
  let j : ℕ := (8*d)*d
  refine ⟨j, by change 0 < (8*d)*d; positivity, ?_⟩
  calc
    (2*j+1)^d ≤ (2^(8*d))^d := by
      apply Nat.pow_le_pow_left
      dsimp [j]
      convert hbound d using 1 <;> ring
    _ = 2^j := (pow_mul 2 (8*d) d).symm

theorem numericalCounterexample {c : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ S : ℕ, S ≤ (2*j+1)*2^j →
      (S : ℝ) ≤ ((2^(2*j) : ℕ) : ℝ) ^ (1/2 + c) := by
  obtain ⟨d, hd, hdc⟩ := chooseDegree hc
  obtain ⟨j, hj, hjd⟩ := chooseIndex hd
  refine ⟨j, hj, ?_⟩
  intro S hS
  have h := certificate (d := d) (j := j) (by omega) hjd hS
  have hcast : ((2^(2*j) : ℕ) : ℝ) = ((2:ℝ)^j)^2 := by
    push_cast
    rw [Nat.mul_comm 2 j, pow_mul]
  rw [hcast]
  apply h.trans
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    (by linarith)

end Submission

namespace Submission
open SimpleGraph

theorem assembly
    (hmp : ∀ t k : ℕ, 2 ≤ t → t^2*(t-1)^k < t^k →
      (multipartiteBlocks t).IsKChoosable k)
    (hpow : ∀ j : ℕ, 1 ≤ j →
      ((2:ℕ)^j)^2*(2^j-1)^(2*j*2^j) < (2^j)^(2*j*2^j)) :
    type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨j, hj, hnum⟩ := numericalCounterexample hc
  let t : ℕ := 2^j
  have ht : 2 ≤ t := by
    change 2 ≤ 2^j
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  have hcomp : (cliqueBlocks t)ᶜ.listChromaticNumber ≤ 2*j*t := by
    rw [cliqueBlocks_compl]
    exact Nat.sInf_le (s := {k | (multipartiteBlocks t).IsKChoosable k})
      (hmp t (2*j*t) ht (hpow j hj))
  have hsum : (cliqueBlocks t).listChromaticNumber +
      (cliqueBlocks t)ᶜ.listChromaticNumber ≤ (2*j+1)*2^j := by
    calc
      _ ≤ t + 2*j*t := Nat.add_le_add (cliqueBlocks_listChromaticNumber_le t) hcomp
      _ = (2*j+1)*2^j := by dsimp [t]; ring
  have hsize : t*t = 2^(2*j) := by
    dsimp [t]
    rw [← pow_add, two_mul]
  have hupper := hnum _ hsum
  rw [← hsize, Nat.cast_add] at hupper
  exact (not_lt_of_ge hupper) (hall (t*t) (Nat.mul_pos (by omega) (by omega)) (cliqueBlocks t))

end Submission


/-! Arithmetic certificate for the multipartite list-colouring estimate. -/

namespace Submission

private theorem first_terms (a k : ℕ) :
    a^(k+1) + (k+1)*a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.pow_le_pow_left (Nat.le_succ a) (k+1)
    calc
      a^(k+1+1) + (k+1+1)*a^(k+1) =
          (a^(k+1)+(k+1)*a^k)*a + a^(k+1) := by ring
      _ ≤ (a+1)^(k+1)*a + (a+1)^(k+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right a ih) h
      _ = (a+1)^(k+1+1) := by ring

theorem double_pred_pow (t : ℕ) (ht : 2 ≤ t) : 2*(t-1)^t < t^t := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a+1 := ⟨t-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have ha : 0 < a := by omega
  have hpos : 0 < a^a := pow_pos ha _
  apply lt_of_lt_of_le _ (first_terms a a)
  rw [pow_succ]
  nlinarith

theorem pow_cert (j : ℕ) (hj : 1 ≤ j) :
    (2^j)^2 * (2^j - 1)^(2*j*2^j) < (2^j)^(2*j*2^j) := by
  have ht : 2 ≤ 2^j := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  have hb := double_pred_pow (2^j) ht
  have he : 2*j ≠ 0 := by omega
  have h : (2*((2^j-1)^(2^j)))^(2*j) < ((2^j)^(2^j))^(2*j) :=
    pow_lt_pow_left₀ hb (Nat.zero_le _) he
  rw [mul_pow] at h
  have hf : (2:ℕ)^(2*j) = (2^j)^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hf] at h
  rw [← pow_mul (2^j-1) (2^j) (2*j), ← pow_mul (2^j) (2^j) (2*j),
    Nat.mul_comm (2^j) (2*j)] at h
  exact h

end Submission


/-! Multipartite blocks are k-choosable when t^2 (t-1)^k < t^k. -/
namespace Submission
open SimpleGraph Finset

noncomputable def wt {V : Type*} (t : ℕ) (L : V → Finset ℕ) (C : Finset ℕ) (A : Finset V) : ℝ :=
  ∑ v ∈ A, (((t-1 : ℕ) : ℝ) / t) ^ (L v ∩ C).card

theorem wt_split {V : Type*} [DecidableEq V] (t : ℕ) (ht : 1 ≤ t) (part : V → Fin t)
    (L : V → Finset ℕ) (a : ℕ) (C : Finset ℕ) (haC : a ∉ C) (A : Finset V) :
    ∑ i : Fin t, wt t L C (A.filter (fun v => ¬ (part v = i ∧ a ∈ L v)))
      = (t : ℝ) * wt t L (insert a C) A := by
  unfold wt
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have htne : (t:ℝ) ≠ 0 := by
    have : (0:ℝ) < t := by exact_mod_cast ht
    exact this.ne'
  have htq : (t:ℝ) * (((t-1 : ℕ) : ℝ) / t) = ((t-1 : ℕ) : ℝ) := by
    field_simp
  by_cases ha : a ∈ L v
  · have hcard : (L v ∩ insert a C).card = (L v ∩ C).card + 1 := by
      rw [Finset.inter_insert_of_mem ha, Finset.card_insert_of_notMem]
      simp [haC]
    rw [hcard, pow_succ]
    have e : ∀ i : Fin t, (if ¬ (part v = i ∧ a ∈ L v) then (((t-1 : ℕ) : ℝ) / t) ^ (L v ∩ C).card else 0)
        = (((t-1 : ℕ) : ℝ) / t) ^ (L v ∩ C).card
          - (if part v = i then (((t-1 : ℕ) : ℝ) / t) ^ (L v ∩ C).card else 0) := by
      intro i
      by_cases hi : part v = i <;> simp [hi, ha]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ,
      if_true]
    have hc : ((t - 1 : ℕ) : ℝ) = (t:ℝ) - 1 := by
      rw [Nat.cast_sub ht]; simp
    rw [hc] at htq ⊢
    generalize ((t:ℝ) - 1) / t = q at htq ⊢
    linear_combination (-(q ^ (L v ∩ C).card)) * htq
  · have hcard : (L v ∩ insert a C) = (L v ∩ C) := by
      rw [Finset.inter_insert_of_notMem ha]
    rw [hcard]
    simp [ha]

theorem core {V : Type*} [DecidableEq V] (t : ℕ) (ht : 1 ≤ t) (part : V → Fin t)
    (L : V → Finset ℕ) (C : Finset ℕ) :
    ∀ A : Finset V, wt t L C A < 1 →
      ∃ g : ℕ → Fin t, ∀ v ∈ A, ∃ c ∈ L v ∩ C, g c = part v := by
  induction C using Finset.induction_on with
  | empty =>
    intro A hA
    have hA' : ((A.card : ℕ) : ℝ) < 1 := by simpa [wt] using hA
    have h0 : A.card < 1 := by exact_mod_cast hA'
    have : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | insert a C haC ih =>
    intro A hA
    have hex : ∃ i : Fin t, wt t L C (A.filter (fun v => ¬ (part v = i ∧ a ∈ L v))) < 1 := by
      by_contra hno
      simp only [not_exists, not_lt] at hno
      have h1 : (t:ℝ) ≤ ∑ i : Fin t, wt t L C (A.filter (fun v => ¬ (part v = i ∧ a ∈ L v))) := by
        calc (t:ℝ) = ∑ _i : Fin t, (1:ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun i _ => hno i)
      rw [wt_split t ht part L a C haC A] at h1
      have : (0:ℝ) < t := by exact_mod_cast ht
      nlinarith
    obtain ⟨i, hi⟩ := hex
    obtain ⟨g, hg⟩ := ih _ hi
    refine ⟨fun c => if c = a then i else g c, ?_⟩
    intro v hv
    by_cases hc : part v = i ∧ a ∈ L v
    · exact ⟨a, by simp [hc.2], by simp [hc.1]⟩
    · obtain ⟨c, hc1, hc2⟩ := hg v (Finset.mem_filter.mpr ⟨hv, hc⟩)
      have hca : c ≠ a := fun h => haC (h ▸ (Finset.mem_inter.mp hc1).2)
      refine ⟨c, ?_, ?_⟩
      · rw [Finset.mem_inter] at hc1 ⊢; exact ⟨hc1.1, Finset.mem_insert_of_mem hc1.2⟩
      · simp [hca, hc2]

theorem multipartite_isKChoosable (t k : ℕ) (ht : 2 ≤ t) (h : t^2*(t-1)^k < t^k) :
    (multipartiteBlocks t).IsKChoosable k := by
  classical
  intro L hL
  have ht1 : 1 ≤ t := by omega
  let part : Fin (t*t) → Fin t := fun v => ⟨v.val / t, Nat.div_lt_of_lt_mul v.isLt⟩
  have hw : wt t L (Finset.univ.biUnion L) Finset.univ < 1 := by
    unfold wt
    have hk : ∀ v : Fin (t*t), (L v ∩ Finset.univ.biUnion L).card = k := by
      intro v
      rw [Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem L (Finset.mem_univ v)), hL v]
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htpos : (0:ℝ) < (t:ℝ)^k := by positivity
    have hcast : ((t^2*(t-1)^k : ℕ) : ℝ) < ((t^k : ℕ) : ℝ) := by exact_mod_cast h
    simp only [Nat.cast_mul, Nat.cast_pow] at hcast ⊢
    rw [div_pow, ← mul_div_assoc, div_lt_one htpos]
    nlinarith [hcast]
  obtain ⟨g, hg⟩ := core t ht1 part L _ Finset.univ hw
  choose f hf1 hf2 using fun v => hg v (Finset.mem_univ v)
  refine ⟨⟨f, fun {u v} huv heq => huv ?_⟩, fun v => (Finset.mem_inter.mp (hf1 v)).1⟩
  have e1 := hf2 u
  have e2 := hf2 v
  have heq' : f u = f v := heq
  rw [heq'] at e1
  have := e1.symm.trans e2
  exact congrArg Fin.val this

end Submission

namespace Submission

theorem result : type_of% @Erdos753.erdos_753 := by
  exact assembly (fun t k ht h => multipartite_isKChoosable t k ht h) (fun j hj => pow_cert j hj)

end Submission
