import FormalConjectures.ErdosProblems.«753»
/-! A grid construction for list coloring and its complement. -/
open SimpleGraph Finset
set_option maxHeartbeats 800000
namespace GridBound
lemma palette {n m k : ℕ} (p : Fin n → Fin m) (L : Fin n → Finset ℕ)
    (hL : ∀ v, (L v).card = k) (hn : 0 < n) (hm : 0 < m)
    (h : n * (m - 1) ^ k < m ^ k) :
    ∃ F : Fin n → ℕ, (∀ v, F v ∈ L v) ∧ ∀ i j, F i = F j → p i = p j := by
  classical
  let S := univ.biUnion L
  have sub (v : Fin n) : L v ⊆ S := fun _ hx => mem_biUnion.mpr ⟨v, mem_univ _, hx⟩
  have hk : k ≤ S.card := (hL ⟨0, hn⟩) ▸ card_le_card (sub ⟨0, hn⟩)
  let T (v : Fin n) (c : ℕ) : Finset (Fin m) :=
    if c ∈ L v then univ.erase (p v) else univ
  let B (v : Fin n) := S.pi (T v)
  let A := S.pi (fun _ => (univ : Finset (Fin m)))
  have ca : A.card = m ^ S.card := by simp [A, card_pi]
  have cb (v : Fin n) : (B v).card = m ^ (S.card - k) * (m - 1) ^ k := by
    change (S.pi (T v)).card = _
    rw [card_pi]
    conv_lhs => arg 1; rw [← sdiff_union_of_subset (sub v)]
    rw [prod_union sdiff_disjoint]
    have h1 : (∏ c ∈ S \ L v, (T v c).card) = m ^ (S.card - k) := by
      calc
        _ = ∏ _c ∈ S \ L v, m := by
          apply prod_congr rfl
          intro c hc
          simp [T, (mem_sdiff.mp hc).2]
        _ = _ := by rw [prod_const, card_sdiff_of_subset (sub v), hL]
    have h2 : (∏ c ∈ L v, (T v c).card) = (m - 1) ^ k := by
      calc
        _ = ∏ _c ∈ L v, (m - 1) := by
          apply prod_congr rfl
          intro c hc
          simp [T, hc, card_erase_of_mem]
        _ = _ := by rw [prod_const, hL]
    rw [h1, h2]
  have lt : (univ.biUnion B).card < A.card := by
    apply lt_of_le_of_lt card_biUnion_le
    simp only [cb, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ca]
    calc
      _ = m ^ (S.card - k) * (n * (m - 1) ^ k) := by ring
      _ < m ^ (S.card - k) * m ^ k := Nat.mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card lt
  have good (v : Fin n) : ∃ c, ∃ hc : c ∈ L v, f c (sub v hc) = p v := by
    by_contra! hb
    apply hf
    refine mem_biUnion.mpr ⟨v, mem_univ _, ?_⟩
    apply mem_pi.mpr
    intro c hc
    by_cases he : c ∈ L v
    · simp [T, he, hb c he]
    · simp [T, he]
  choose F hF eq using good
  refine ⟨F, hF, fun i j hij => ?_⟩
  rw [← eq i, ← eq j]
  exact congrArg (fun x : ↥S => f x.val x.property)
    (show (⟨F i, sub i (hF i)⟩ : ↥S) = ⟨F j, sub j (hF j)⟩ from Subtype.ext hij)

lemma grid {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (size : n ≤ m * k) (h : n * (m - 1) ^ k < m ^ k) :
    ∃ G : SimpleGraph (Fin n), G.listChromaticNumber ≤ k ∧ Gᶜ.listChromaticNumber ≤ k := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := Fin m × Fin k) (by simpa using size)
  let p (i : Fin n) := (e i).1
  let q (i : Fin n) := (e i).2
  let G := fromRel (fun i j => p i = p j)
  refine ⟨G, Nat.sInf_le ?_, Nat.sInf_le ?_⟩
  · change G.IsKChoosable k
    intro L hL
    have aux (s : Finset (Fin n)) : ∃ f : Fin n → ℕ, (∀ i ∈ s, f i ∈ L i) ∧
        ∀ i ∈ s, ∀ j ∈ s, p i = p j → f i = f j → i = j := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp⟩
      | @insert v s hv ih =>
        obtain ⟨f, hf, inj⟩ := ih
        let U := s.filter (fun i => p i = p v)
        have small : U.card ≤ (univ.erase (q v)).card := by
          apply card_le_card_of_injOn q
          · intro i hi
            obtain ⟨hi, hp⟩ := mem_filter.mp hi
            refine mem_erase.mpr ⟨fun he => hv ?_, mem_univ _⟩
            rwa [← e.injective (show e i = e v from Prod.ext hp he)]
          · intro i hi j hj he
            exact e.injective (Prod.ext ((mem_filter.mp hi).2.trans
              (mem_filter.mp hj).2.symm) he)
        have lt : (U.image f).card < (L v).card := by
          rw [hL, ← Fintype.card_fin k, ← card_univ]
          exact lt_of_le_of_lt (card_image_le.trans small)
            (card_lt_card (erase_ssubset (mem_univ _)))
        obtain ⟨a, ha, avoid⟩ := exists_mem_notMem_of_card_lt_card lt
        have diff (i) (hi : i ∈ s) (hp : p i = p v) : f i ≠ a :=
          fun he => avoid (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hp⟩, he⟩)
        refine ⟨fun i => if i = v then a else f i, ?_, ?_⟩
        · intro i hi
          by_cases he : i = v
          · subst i; simpa using ha
          · simpa [he] using hf i ((mem_insert.mp hi).resolve_left he)
        · intro i hi j hj hp he
          by_cases h₁ : i = v
          · subst i
            by_cases h₂ : j = v
            · exact h₂.symm
            · simp only [if_neg h₂] at he
              exact (diff j ((mem_insert.mp hj).resolve_left h₂) hp.symm he.symm).elim
          · have hi' := (mem_insert.mp hi).resolve_left h₁
            by_cases h₂ : j = v
            · subst j
              simp only [if_neg h₁] at he
              exact (diff i hi' hp he).elim
            · simp only [if_neg h₁, if_neg h₂] at he
              exact inj i hi' j ((mem_insert.mp hj).resolve_left h₂) hp he
    obtain ⟨f, hf, inj⟩ := aux univ
    refine ⟨Coloring.mk f ?_, fun i => hf i (mem_univ _)⟩
    intro i j hij he
    change i ≠ j ∧ (p i = p j ∨ p j = p i) at hij
    exact hij.1 (inj i (mem_univ _) j (mem_univ _) (hij.2.elim id Eq.symm) he)
  · change Gᶜ.IsKChoosable k
    intro L hL
    obtain ⟨f, hf, ho⟩ := palette p L hL hn hm h
    refine ⟨Coloring.mk f ?_, hf⟩
    intro i j hij he
    obtain ⟨hne, hnot⟩ := (compl_adj G i j).mp hij
    exact hnot ⟨hne, Or.inl (ho i j he)⟩

lemma count_condition {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (bound : (m : ℝ) * Real.log n < k) : n * (m - 1) ^ k < m ^ k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiv : Real.log n < (k : ℝ) / m := (lt_div_iff₀ hm').mpr (by rwa [mul_comm])
  have hpow : (((m : ℝ) - 1) / m) ^ k ≤ Real.exp (-(k / (m : ℝ))) := by
    have base : ((m : ℝ) - 1) / m ≤ Real.exp (-1 / (m : ℝ)) := by
      convert Real.add_one_le_exp (-1 / (m : ℝ)) using 1
      field_simp
      <;> ring
    have hp := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hm1) hm'.le) base k
    rw [← Real.exp_nat_mul, show (k : ℝ) * (-1 / (m : ℝ)) = -((k : ℝ) / m) by ring] at hp
    exact hp
  have hreal : (n : ℝ) * ((m : ℝ) - 1) ^ k < (m : ℝ) ^ k := by
    have ht : (n : ℝ) * (((m : ℝ) - 1) / m) ^ k < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow hn'.le)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact (Real.log_lt_iff_lt_exp hn').mp hdiv
    rw [div_pow, ← mul_div_assoc] at ht
    exact (div_lt_one (pow_pos hm' k)).mp ht
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ m from hm)] at hreal
  exact_mod_cast hreal

theorem alon_bound : type_of% @Erdos753.erdos_753.variants.alon := by
  refine ⟨6, by norm_num, ?_⟩
  intro n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  let l := Real.log n
  have hl2 : 1 / 2 < l := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2
    unfold l
    linarith [Real.log_two_gt_d9]
  have hl : 0 < l := by linarith
  have hln : l ≤ n := by unfold l; linarith [Real.log_le_sub_one_of_pos hn']
  let s := Real.sqrt (n * l)
  have hs : 0 < s := by unfold s; positivity
  have sq : s ^ 2 = n * l := Real.sq_sqrt (by positivity)
  have one : 1 ≤ s := by nlinarith [mul_le_mul hn2 hl2.le (by norm_num) hn'.le]
  have ls : l ≤ s := by nlinarith [mul_le_mul_of_nonneg_right hln hl.le]
  let m := ⌈s / l⌉₊
  let k := ⌈2 * s⌉₊
  have ml : s / l ≤ (m : ℝ) := Nat.le_ceil _
  have mu : (m : ℝ) < s / l + 1 := Nat.ceil_lt_add_one (by positivity)
  have kl : 2 * s ≤ (k : ℝ) := Nat.le_ceil _
  have ku : (k : ℝ) < 2 * s + 1 := Nat.ceil_lt_add_one (by positivity)
  have mp : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) ml
  have hm : 0 < m := by exact_mod_cast mp
  have size : n ≤ m * k := by
    have hreal : (n : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
      calc
        (n : ℝ) = s / l * s := by
          rw [div_mul_eq_mul_div, ← pow_two, sq, mul_div_cancel_right₀ _ hl.ne']
        _ ≤ _ := mul_le_mul ml (by linarith) hs.le mp.le
    exact_mod_cast hreal
  have bound : (m : ℝ) * Real.log n < k := by
    change (m : ℝ) * l < k
    have hmul := mul_lt_mul_of_pos_right mu hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hmul
    linarith
  have hn0 : 0 < n := by omega
  obtain ⟨G, hG, hC⟩ := grid hn0 hm size (count_condition hn0 hm bound)
  refine ⟨G, ?_⟩
  rw [← Real.sqrt_eq_rpow]
  change (G.listChromaticNumber : ℝ) + (Gᶜ.listChromaticNumber : ℝ) ≤ 6 * s
  have h1 : (G.listChromaticNumber : ℝ) ≤ k := by exact_mod_cast hG
  have h2 : (Gᶜ.listChromaticNumber : ℝ) ≤ k := by exact_mod_cast hC
  linarith

end GridBound

theorem Submission.result : type_of% @Erdos753.erdos_753 := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨C, hC, hg⟩ := GridBound.alon_bound
  have ev := (isLittleO_log_rpow_atTop (r := c + c) (by positivity)).bound
    (show 0 < 1 / C ^ 2 by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ev
  obtain ⟨n, hn⟩ := exists_nat_gt (max a 2)
  have hn2 : (2 : ℝ) ≤ n := (le_max_right _ _).trans hn.le
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog := ha n ((le_max_left _ _).trans hn.le)
  change ‖Real.log n‖ ≤ 1 / C ^ 2 * ‖(n : ℝ) ^ (c + c)‖ at hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_pos (Real.rpow_pos_of_pos hn0 _), Real.rpow_add hn0, ← pow_two,
    one_div, inv_mul_eq_div] at hlog
  have hsq : (Real.sqrt (Real.log n)) ^ 2 ≤ ((n : ℝ) ^ c / C) ^ 2 := by
    rw [Real.sq_sqrt (Real.log_nonneg (by linarith)), div_pow]
    exact hlog
  have hs : C * Real.sqrt (Real.log n) ≤ (n : ℝ) ^ c := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact le_of_sq_le_sq hsq (by positivity)
  obtain ⟨G, hG⟩ := hg n hn2'
  apply (hall n (by omega) G).not_ge
  apply hG.trans
  rw [Real.rpow_add hn0, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hn0.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
