import FormalConjectures.ErdosProblems.«639»

/-! A low-degree deletion argument for uncovered edges. -/

open Finset Filter
namespace Submission
noncomputable section
open scoped Classical
variable {n : ℕ} (C : Sym2 (Fin n) → Fin 2)

def G : SimpleGraph (Fin n) where
  Adj x y := s(x,y) ∈ Erdos639.uncoveredEdges C
  symm := by
    constructor
    intro x y h
    rwa [Sym2.eq_swap]
  loopless := by
    constructor
    intro x h
    exact h.1 (Sym2.mk_isDiag_iff.mpr rfl)

theorem forbids {x y z : Fin n} (h : (G C).Adj x y) (a : z ≠ x) (b : z ≠ y)
    (u : C s(x,z) = C s(x,y)) (v : C s(y,z) = C s(x,y)) : False :=
  h.2 x y rfl ⟨z, a, b, u, v⟩

variable {V : Type} (g : SimpleGraph V)
def N (S : Finset V) (x : V) : Finset V := S.filter (g.Adj x)
def D (S : Finset V) (x : V) := (N g S x).card
def T (S : Finset V) := ∑ x ∈ S, D g S x

theorem count (S : Finset V) (x : V) :
    D g S x = ∑ y ∈ S, if g.Adj x y then 1 else 0 := by
  simp [D, N]

theorem two : ∀ {a b c : Fin 2}, a ≠ c → b ≠ c → a = b := by decide

theorem center (hn : 6 ≤ n) (S : Finset (Fin n))
    (large : ∀ i ∈ S, 3 < D (G C) S i)
    {x y z : Fin n} (hx : x ∈ S)
    (xy : (G C).Adj x y) (xz : (G C).Adj x z) (yz : (G C).Adj y z)
    (same : C s(x,y) = C s(x,z)) : False := by
  have diff : C s(y,z) ≠ C s(x,y) := fun eq =>
    forbids C xy xz.ne.symm yz.ne.symm same.symm eq
  have other (i : Fin n) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) :
      C s(x,i) ≠ C s(x,y) := by
    intro e
    have a := forbids C xy ix iy e
    have b := forbids C xz ix iz (e.trans same)
    exact forbids C yz iy iz (two a diff) (two b (same ▸ diff : C s(y,z) ≠ C s(x,z)))
  have pick (i : Fin n) (hi : i ∈ S) :
      ∃ j ∈ S, (G C).Adj i j ∧ j ≠ x ∧ j ≠ y ∧ j ≠ z := by
    by_contra! bad
    have sub : N (G C) S i ⊆ ({x,y,z} : Finset (Fin n)) := by
      intro j hj
      obtain ⟨hj, ij⟩ := mem_filter.mp hj
      simp only [mem_insert, mem_singleton]
      by_cases jx : j = x
      · exact Or.inl jx
      by_cases jy : j = y
      · exact Or.inr (Or.inl jy)
      exact Or.inr (Or.inr (bad j hj ij jx jy))
    have h := card_le_card sub
    have u := large i hi
    unfold D at u
    have a := card_insert_le x ({y,z} : Finset (Fin n))
    have b := card_insert_le y ({z} : Finset (Fin n))
    rw [card_singleton] at b
    omega
  obtain ⟨w, hw, xw, wx, wy, wz⟩ := pick x hx
  obtain ⟨v, _, wv, vx, vy, vz⟩ := pick w hw
  have red (a b : Fin n) (xa : (G C).Adj x a)
      (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
      (bx : b ≠ x) (by' : b ≠ y) (bz : b ≠ z) (ba : b ≠ a) :
      C s(a,b) = C s(x,y) := by
    have p := other a ax ay az
    have q := other b bx by' bz
    exact two (forbids C xa bx ba (two q p)) (Ne.symm p)
  have rwv := red w v xw wx wy wz vx vy vz wv.ne.symm
  have smallSet : ({x,y,z,w,v} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have a := card_insert_le x ({y,z,w,v} : Finset (Fin n))
    have b := card_insert_le y ({z,w,v} : Finset (Fin n))
    have c := card_insert_le z ({w,v} : Finset (Fin n))
    have d := card_insert_le w ({v} : Finset (Fin n))
    rw [card_singleton] at d
    omega
  obtain ⟨u, _, hu⟩ := exists_mem_notMem_of_card_lt_card smallSet
  simp only [mem_insert, mem_singleton, not_or] at hu
  obtain ⟨ux, uy, uz, uw, uv⟩ := hu
  have sub : N (G C) S x ⊆ ({y,z,w} : Finset (Fin n)) := by
    intro t ht
    obtain ⟨_, xt⟩ := mem_filter.mp ht
    simp only [mem_insert, mem_singleton]
    by_contra! h
    obtain ⟨ty, tz, tw⟩ := h
    by_cases tv : t = v
    · subst t
      apply forbids C wv uw uv
      · exact (red w u xw wx wy wz ux uy uz uw).trans rwv.symm
      · exact (red v u xt vx vy vz ux uy uz uv).trans rwv.symm
    apply forbids C wv tw tv
    · exact (red w t xw wx wy wz xt.ne.symm ty tz tw).trans rwv.symm
    · rw [@Sym2.eq_swap _ v t]
      exact (red t v xt xt.ne.symm ty tz vx vy vz (Ne.symm tv)).trans rwv.symm
  have h := card_le_card sub
  have e := large x hx
  unfold D at e
  have a := card_insert_le y ({z,w} : Finset (Fin n))
  have b := card_insert_le z ({w} : Finset (Fin n))
  rw [card_singleton] at b
  omega

theorem free (hn : 6 ≤ n) (S : Finset (Fin n)) (large : ∀ i ∈ S, 3 < D (G C) S i)
    {x y z : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : (G C).Adj x y) (xz : (G C).Adj x z) (yz : (G C).Adj y z) : False := by
  have a := center C hn S large hx xy xz yz
  have b := center C hn S large hy xy.symm yz xz
  have c := center C hn S large hz xz.symm yz.symm xy
  rw [@Sym2.eq_swap _ y x] at b
  rw [@Sym2.eq_swap _ z x, @Sym2.eq_swap _ z y] at c
  exact a (two b c)

theorem mantel (S : Finset V)
    (free : ∀ {x y z : V}, x ∈ S → y ∈ S → z ∈ S →
        g.Adj x y → g.Adj x z → g.Adj y z → False) :
    2 * T g S ≤ S.card ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [T]
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (D g S) hs
  let A := N g S x
  let B := S \ A
  have sub : A ⊆ S := filter_subset _ _
  have size : B.card + A.card = S.card := card_sdiff_add_card_eq_card sub
  have left : ∑ y ∈ A, D g S y ≤ A.card * B.card := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    apply card_le_card
    intro z hz
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    obtain ⟨hz, yz⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hz, fun ha => free hx hy hz xy (mem_filter.mp ha).2 yz⟩
  have right : ∑ y ∈ B, D g S y ≤ B.card * A.card := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    exact fun y hy => hmax y (mem_sdiff.mp hy).1
  have eq : (∑ y ∈ B, D g S y) + (∑ y ∈ A, D g S y) = T g S :=
    sum_sdiff sub
  rw [← eq, ← size]
  have bound : 4 * (A.card * B.card) ≤ (B.card + A.card)^2 := by
    rcases le_total A.card B.card with h | h <;>
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h <;> rw [hk] <;> nlinarith
  nlinarith

theorem deleteVertex [DecidableEq V] (S : Finset V) (x : V) (hx : x ∈ S) :
    T g S = T g (S.erase x) + 2 * D g S x := by
  have step (y : V) : D g S y =
      D g (S.erase x) y + (if g.Adj x y then 1 else 0) := by
    rw [count, count, g.adj_comm x y]
    exact (sum_erase_add S (fun z => if g.Adj y z then 1 else 0) hx).symm
  have last : (∑ y ∈ S.erase x, if g.Adj x y then 1 else 0) = D g S x := by
    rw [count, ← sum_erase_add S (fun z => if g.Adj x z then 1 else 0) hx]
    simp
  unfold T
  rw [← sum_erase_add S (D g S) hx]
  have mid : (∑ y ∈ S.erase x, D g S y) =
      (∑ y ∈ S.erase x, D g (S.erase x) y) + D g S x := by
    rw [← last, ← sum_add_distrib]
    exact sum_congr rfl (fun y _ => step y)
  rw [mid]
  omega

theorem bound (hn : 6 ≤ n) (S : Finset (Fin n)) :
    5 ≤ S.card → 2 * T (G C) S ≤ max (S.card ^ 2) (12 * S.card - 20) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    by_cases five : S.card = 5
    · have trivBound : T (G C) S ≤ S.card * 4 := by
        rw [← smul_eq_mul]
        apply sum_le_card_nsmul
        intro i hi
        have sub : N (G C) S i ⊆ S.erase i := by
          intro j hj
          obtain ⟨hj, ij⟩ := mem_filter.mp hj
          exact mem_erase.mpr ⟨ij.ne.symm, hj⟩
        exact (card_le_card sub).trans (by have := card_erase_add_one hi; omega)
      rw [five] at trivBound ⊢
      omega
    by_cases large : ∀ i ∈ S, 3 < D (G C) S i
    · exact le_max_of_le_left (mantel (G C) S (fun hx hy hz => free C hn S large hx hy hz))
    push Not at large
    obtain ⟨x, hx, small⟩ := large
    have e := card_erase_add_one hx
    have recBound := ih (S.erase x) (erase_ssubset hx) (by omega)
    rw [deleteVertex (G C) S x hx, ← e]
    rcases le_max_iff.mp recBound with h | h
    · by_cases big : 6 ≤ (S.erase x).card
      · apply le_max_of_le_left
        nlinarith
      · have eq : (S.erase x).card = 5 := by omega
        rw [eq] at h ⊢
        omega
    · apply le_max_of_le_right
      omega

theorem convertCount : T (G C) univ = 2 * (Erdos639.uncoveredEdges C).ncard := by
  have edges : Erdos639.uncoveredEdges C = ((G C).edgeFinset : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.coe_edgeFinset]
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => rw [SimpleGraph.mem_edgeSet]; rfl
  rw [edges, Set.ncard_coe_finset, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold D
  congr 1
  ext y
  simp [N]

end
end Submission

open Submission in
theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  refine eventually_atTop.2 ⟨10, ?_⟩
  intro n hn C
  have h := bound C (by omega) univ (by simpa using (show 5 ≤ n by omega))
  have p : 12 * n - 20 ≤ n^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have : 12 * (10+k) ≤ (10+k)^2 + 20 := by nlinarith
    omega
  rw [convertCount, card_univ, Fintype.card_fin, max_eq_left p] at h
  change (Erdos639.uncoveredEdges C).ncard ≤ n ^ 2 / 4
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  omega
