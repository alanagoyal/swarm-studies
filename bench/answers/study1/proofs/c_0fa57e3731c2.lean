import FormalConjectures.ErdosProblems.«966»

namespace Oak
def enc (B : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _+1, w => w 0 + B * enc B (fun i => w i.succ)

theorem digit_rigid (k B : ℕ) (hk : 2 ≤ k) (hB : (k+1)*(k-1) < B)
    {n : ℕ} (x y z : Fin n → ℕ)
    (hx : ∀ i, x i < k) (hy : ∀ i, y i < k) (hz : ∀ i, z i < k)
    (h : k*enc B y + enc B x = k*enc B x + enc B z) :
    enc B x = enc B z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let X := enc B (fun i : Fin n => x i.succ)
    let Y := enc B (fun i : Fin n => y i.succ)
    let Z := enc B (fun i : Fin n => z i.succ)
    change k*(y 0+B*Y)+(x 0+B*X) = k*(x 0+B*X)+(z 0+B*Z) at h
    have hh : (k*y 0+x 0)+B*(k*Y+X) = (k*x 0+z 0)+B*(k*X+Z) := by
      linear_combination h
    have bound (a b : ℕ) (ha : a < k) (hb : b < k) : k*a+b<B := by
      have hm := Nat.mul_le_mul_left k (show a ≤ k-1 by omega)
      calc
        k*a+b ≤ k*(k-1)+(k-1) := by omega
        _ = (k+1)*(k-1) := by ring
        _ < B := hB
    have lo := congrArg (fun t => t % B) hh
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound _ _ (hy 0) (hx 0)),
      Nat.mod_eq_of_lt (bound _ _ (hx 0) (hz 0))] at lo
    have hlo := congrArg (fun t => t % k) lo
    simp [Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hz 0)] at hlo
    have ht : k*Y+X = k*X+Z := by
      have hp : B*(k*Y+X) = B*(k*X+Z) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) hp
    have ht' : X=Z := ih _ _ _ (fun i => hx i.succ) (fun i => hy i.succ)
      (fun i => hz i.succ) ht
    change x 0+B*X = z 0+B*Z
    rw [hlo, ht']

theorem enc_lin (B a : ℕ) : ∀ {n : ℕ} (f g : Fin n → ℕ),
    enc B (fun i => f i + a * g i) = enc B f + a * enc B g
  | 0, _, _ => by simp [enc]
  | n+1, f, g => by
    simp only [enc]
    rw [enc_lin B a (fun i => f i.succ) (fun i => g i.succ)]
    ring

theorem enc_pos (B : ℕ) (hB : 0 < B) : ∀ {n : ℕ} (w : Fin n → ℕ) (i : Fin n),
    0 < w i → 0 < enc B w
  | 0, _, i, _ => i.elim0
  | n+1, w, i, h => by
    simp only [enc]
    cases i using Fin.cases with
    | zero => omega
    | succ j =>
      have h1 := enc_pos B hB (fun i => w i.succ) j h
      have h2 : 0 < B * enc B (fun i => w i.succ) := Nat.mul_pos hB h1
      omega

theorem encard_ap (a d k : ℕ) (hd : 0 < d) :
    ENat.card ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ) = k := by
  have hS : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} : Set ℕ)
      = (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x; simp [smul_eq_mul]
  show Set.encard _ = _
  rw [hS, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective, Finset.card_range]
  intro m n h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_right hd (by omega)

theorem main (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) : ∃ A : Set ℕ, A.IsAPOfLengthFree (k + 1) ∧
      ∀ coloring : A → Fin r, ContainsMonoAPofLength coloring k := by
  obtain ⟨ι, hι, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B := k * k
  let E : (ι → Fin k) → ℕ := fun w => enc B (fun j => (w (e.symm j) : ℕ))
  have hBk : (k+1)*(k-1) < B := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hj
    simp only [B, Nat.add_sub_cancel]
    nlinarith
  refine ⟨Set.range E, ?_, ?_⟩
  · intro t ht hap
    exfalso
    obtain ⟨a, d, hcard, hset⟩ := hap
    have mem : ∀ m : ℕ, m ≤ k → a + m * d ∈ Set.range E := fun m hm =>
      ht (by rw [hset]; exact ⟨m, by exact_mod_cast (show m < k+1 by omega), by simp [smul_eq_mul]⟩)
    obtain ⟨x, hx⟩ := mem 0 (by omega)
    obtain ⟨y, hy⟩ := mem 1 (by omega)
    obtain ⟨z, hz⟩ := mem k le_rfl
    have key := digit_rigid k B hk hBk (fun j => (x (e.symm j) : ℕ)) (fun j => (y (e.symm j) : ℕ))
      (fun j => (z (e.symm j) : ℕ)) (fun j => (x _).isLt) (fun j => (y _).isLt)
      (fun j => (z _).isLt) (by
        change k * E y + E x = k * E x + E z
        rw [hx, hy, hz]; ring)
    change E x = E z at key
    rw [hx, hz] at key
    have hkd : k * d = 0 := by nlinarith
    have hd : d = 0 := by
      rcases Nat.mul_eq_zero.mp hkd with h | h
      · omega
      · exact h
    subst hd
    have : t = {a} := by
      rw [hset]; ext x; simp only [Set.mem_setOf_eq, smul_zero, add_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, h⟩; exact h.symm
      · rintro rfl; exact ⟨0, by simp, rfl⟩
    rw [this] at hcard
    simp at hcard
    norm_cast at hcard
    omega
  · intro coloring
    let C : (ι → Fin k) → Fin r := fun w => coloring ⟨E w, w, rfl⟩
    obtain ⟨l, c, hl⟩ := hHJ C
    refine ⟨c, Set.range (fun x : Fin k => (⟨E (l x), l x, rfl⟩ : Set.range E)), ?_, ?_⟩
    · let f0 : Fin (Fintype.card ι) → ℕ := fun j => ((l.idxFun (e.symm j)).getD ⟨0, by omega⟩ : ℕ)
      let δ : Fin (Fintype.card ι) → ℕ := fun j => if l.idxFun (e.symm j) = none then 1 else 0
      have hE : ∀ x : Fin k, E (l x) = enc B f0 + (x : ℕ) * enc B δ := by
        intro x
        rw [← enc_lin]
        show enc B _ = _
        congr 1; funext j
        rw [Combinatorics.Line.apply_def]
        cases h : l.idxFun (e.symm j) <;> simp [f0, δ, h]
      have hdpos : 0 < enc B δ := by
        obtain ⟨i, hi⟩ := l.proper
        exact enc_pos B (by positivity) δ (e i) (by simp [δ, hi])
      have hS : ((fun x : Set.range E => (x : ℕ)) '' Set.range (fun x : Fin k => (⟨E (l x), l x, rfl⟩ : Set.range E)))
          = {m | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), enc B f0 + n • enc B δ = m} := by
        ext m
        simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq, smul_eq_mul]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨x.val, by exact_mod_cast x.isLt, (hE x).symm⟩
        · rintro ⟨n, hn, rfl⟩
          have hn' : n < k := by exact_mod_cast hn
          exact ⟨_, ⟨⟨n, hn'⟩, rfl⟩, hE ⟨n, hn'⟩⟩
      refine ⟨enc B f0, enc B δ, ?_, hS⟩
      rw [hS]; exact encard_ap _ _ _ hdpos
    · rintro _ ⟨x, rfl⟩
      exact hl x

end Oak

theorem Submission.result : type_of% @Erdos966.erdos_966 := by
  intro k r hk hr
  exact Oak.main k r hk hr