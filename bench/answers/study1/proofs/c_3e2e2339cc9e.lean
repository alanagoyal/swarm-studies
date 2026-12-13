import FormalConjectures.ErdosProblems.«639»
/-! An uncovered-edge triangle forces a vertex of small degree. -/
namespace Erdos639Partial
variable {V : Type*}
def Clean (G : SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∀ {a b z : V}, G.Adj a b → z ≠ a → z ≠ b →
    ¬ ((R a b ↔ R a z) ∧ (R a b ↔ R b z))

def Five (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ (a b c d : V), ∃ x ∈ S, G.Adj v x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d

private theorem apex {G : SimpleGraph V} {R : V → V → Prop} {S : Finset V}
    (sym : ∀ i j, R i j ↔ R j i) (clean : Clean G R) (five : Five G S)
    {a b c : V} (am : a ∈ S) (ab : G.Adj a b) (ac : G.Adj a c)
    (bc : G.Adj b c) (same : R a b ↔ R a c) : False := by
  have out (v : V) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) :
      R a v ↔ ¬ R a b := by
    have h₁ := clean ab ac.ne.symm bc.ne.symm
    have h₂ := clean ab va vb
    have h₃ := clean ac va vc
    have h₄ := clean bc vb vc
    grind only
  have twin (v u : V) (av : G.Adj a v) (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c)
      (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c) (uv : u ≠ v) : R v u ↔ R a b := by
    have h₁ := out v va vb vc
    have h₂ := out u ua ub uc
    have h₃ := clean av ua uv
    grind only
  obtain ⟨x, xm, ax, xa, xb, xc, _⟩ := five a am a b c c
  obtain ⟨y, _, ay, ya, yb, yc, yx⟩ := five a am a b c x
  obtain ⟨w, _, xw, wa, wb, wc, wy⟩ := five x xm a b c y
  have h₁ := twin x y ax xa xb xc ya yb yc yx
  have h₂ := twin x w ax xa xb xc wa wb wc xw.ne.symm
  have h₃ := twin y w ay ya yb yc wa wb wc wy
  have h₄ := clean xw yx wy.symm
  have h₅ := sym w y
  grind only

theorem five_triangle_free {G : SimpleGraph V} {R : V → V → Prop} {S : Finset V}
    (sym : ∀ i j, R i j ↔ R j i) (clean : Clean G R) (five : Five G S)
    {a b c : V} (am : a ∈ S) (bm : b ∈ S) (cm : c ∈ S)
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  by_cases h : R a b ↔ R a c
  · exact apex sym clean five am ab ac bc h
  by_cases j : R b a ↔ R b c
  · exact apex sym clean five bm ab.symm bc ac j
  apply apex sym clean five cm ac.symm bc.symm ab
  have h₁ := sym a b
  have h₂ := sym a c
  have h₃ := sym b c
  grind only
end Erdos639Partial
namespace Erdos639Partial
open Finset
variable {V : Type*} [DecidableEq V]
noncomputable def inside (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact S.sym2.filter (· ∈ G.edgeSet)

@[simp] theorem mem_inside {G : SimpleGraph V} {S : Finset V} {a b : V} :
    s(a,b) ∈ inside G S ↔ a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
  classical
  simp [inside, and_assoc]

private theorem erase_general (G : SimpleGraph V) (S : Finset V) (v : V) (L : Finset V)
    (h : ∀ x ∈ S, G.Adj v x → x ∈ L) :
    (inside G S).card ≤ (inside G (S.erase v)).card + L.card := by
  classical
  have cover : inside G S ⊆ inside G (S.erase v) ∪ L.image (fun x => s(v,x)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro hij
      obtain ⟨im, jm, adj⟩ := mem_inside.mp hij
      by_cases iv : i = v
      · subst i
        exact mem_union_right _ (mem_image.mpr ⟨j, h j jm adj, rfl⟩)
      by_cases jv : j = v
      · subst j
        exact mem_union_right _ (mem_image.mpr ⟨i, h i im adj.symm, Sym2.eq_swap⟩)
      exact mem_union_left _ (mem_inside.mpr ⟨mem_erase.mpr ⟨iv,im⟩, mem_erase.mpr ⟨jv,jm⟩,adj⟩)
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left card_image_le _

private theorem erase_bound (G : SimpleGraph V) (S : Finset V) {v a b c d : V}
    (h : ∀ x ∈ S, G.Adj v x → x ∈ ({a,b,c,d} : Finset V)) :
    (inside G S).card ≤ (inside G (S.erase v)).card + 4 := by
  classical
  let L : Finset V := {a,b,c,d}
  have small : L.card ≤ 4 := by
    dsimp [L]
    calc
      _ ≤ _ := card_insert_le _ _
      _ ≤ 4 := by
        have h₁ := card_insert_le b ({c,d} : Finset V)
        have h₂ := card_insert_le c ({d} : Finset V)
        simp only [card_singleton] at h₂
        omega
  exact (erase_general G S v L h).trans (Nat.add_le_add_left small _)

theorem peel (G : SimpleGraph V) (S : Finset V) :
    ∃ T ⊆ S, Five G T ∧ (inside G S).card ≤ (inside G T).card + 4*(S.card-T.card) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : Five G S
    · exact ⟨S, Subset.rfl, h, by simp⟩
    unfold Five at h
    push_neg at h
    obtain ⟨v, vm, a,b,c,d,h⟩ := h
    have restr : ∀ x ∈ S, G.Adj v x → x ∈ ({a,b,c,d} : Finset V) := by
      intro x xm adj
      specialize h x xm adj
      simp only [mem_insert,mem_singleton]
      tauto
    have bound := erase_bound G S restr
    obtain ⟨T,sub,five,q⟩ := ih (S.erase v) (erase_ssubset vm)
    refine ⟨T, sub.trans (erase_subset _ _), five, ?_⟩
    have cardSub := card_le_card sub
    have hc := card_erase_of_mem vm
    have hp := card_pos.mpr ⟨v,vm⟩
    omega
end Erdos639Partial
namespace Erdos639Partial
open Finset
variable {V : Type*} [DecidableEq V]
private theorem mantel (G : SimpleGraph V) (S : Finset V)
    (free : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj a c → G.Adj b c → False) :
    4*(inside G S).card ≤ S.card^2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : inside G S = ∅
    · simp [empty]
    obtain ⟨e,em⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨am,bm,ab⟩ := mem_inside.mp em
      let T := (S.erase a).erase b
      have bm' : b ∈ S.erase a := mem_erase.mpr ⟨ab.ne.symm,bm⟩
      have subT : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have ssT : T ⊂ S := (erase_ssubset bm').trans (erase_ssubset am)
      have IH := ih T ssT (fun i im j jm k km => free i (subT im) j (subT jm) k (subT km))
      let A := S.filter (G.Adj a)
      let B := (S.erase a).filter (G.Adj b)
      have h₁ := erase_general G S a A (fun x xm adj => mem_filter.mpr ⟨xm,adj⟩)
      have h₂ := erase_general G (S.erase a) b B (fun x xm adj => mem_filter.mpr ⟨xm,adj⟩)
      change (inside G (S.erase a)).card ≤ (inside G T).card + B.card at h₂
      have disj : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro x xa xb
        obtain ⟨xm,ax⟩ := mem_filter.mp xa
        exact free a am b bm x xm ab ax (mem_filter.mp xb).2
      have sub : A ∪ B ⊆ S.erase a := by
        intro x hx
        rcases mem_union.mp hx with ha | hb
        · obtain ⟨xm,ax⟩ := mem_filter.mp ha
          exact mem_erase.mpr ⟨ax.ne.symm,xm⟩
        · exact (mem_filter.mp hb).1
      have dc := card_le_card sub
      rw [card_union_of_disjoint disj] at dc
      have hc := card_erase_of_mem am
      have hc' : T.card = (S.erase a).card - 1 := card_erase_of_mem bm'
      have pos₁ := card_pos.mpr ⟨a,am⟩
      have pos₂ := card_pos.mpr ⟨b,bm'⟩
      have eq : S.card = T.card + 2 := by omega
      have ed : (inside G S).card ≤ (inside G T).card + T.card + 1 := by omega
      rw [eq]
      nlinarith

end Erdos639Partial
open Erdos639Partial Finset Filter

private theorem quadratic {n t : ℕ} (hn : 16 ≤ n) (ht : t ≤ n) :
    t^2 + 16*(n-t) ≤ n^2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  simp only [Nat.add_sub_cancel_left]
  have hd : 16 ≤ t+d+t := by omega
  nlinarith [Nat.mul_le_mul_left d hd]

theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  classical
  apply Filter.eventually_atTop.2
  refine ⟨16, ?_⟩
  intro n hn C
  let E := Erdos639.uncoveredEdges C
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => s(i,j) ∈ E
    symm := ⟨by
      intro i j h
      change s(j,i) ∈ E
      rw [show s(j,i) = s(i,j) from Sym2.eq_swap]
      exact h⟩
    loopless := by
      first
      | exact ⟨fun i h => h.1 (by simp)⟩
      | exact fun i h => h.1 (by simp)
  }
  let R := fun (i j : Fin n) => C s(i,j) = 0
  have sym i j : R i j ↔ R j i := by
    change (C s(i,j) = 0) ↔ (C s(j,i) = 0)
    rw [show s(i,j) = s(j,i) from Sym2.eq_swap]
  have eqcol {i j : Fin 2} (h : i = 0 ↔ j = 0) : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all
  have cl : Clean G R := by
    intro i j z ij zi zj h
    change s(i,j) ∈ Erdos639.uncoveredEdges C at ij
    exact ij.2 i j rfl ⟨z,zi,zj,(eqcol h.1).symm,(eqcol h.2).symm⟩
  obtain ⟨T, sub, five, count⟩ := peel G univ
  have free := @five_triangle_free _ G R T sym cl five
  have mant := Erdos639Partial.mantel G T (fun a am b bm c cm ab ac bc => free am bm cm ab ac bc)
  have ct := card_le_card sub
  simp only [card_univ, Fintype.card_fin] at ct count
  have poly := quadratic hn ct
  have he : E = (inside G univ : Set (Sym2 (Fin n))) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      change s(i,j) ∈ E ↔ s(i,j) ∈ inside G univ
      rw [mem_inside]
      simp [G]
  change E.ncard ≤ n^2/4
  rw [he, Set.ncard_coe_finset]
  omega