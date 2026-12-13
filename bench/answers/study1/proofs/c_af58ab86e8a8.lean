import FormalConjectures.ErdosProblems.«639»
open Finset Filter
open scoped Classical
namespace Maple
variable {V : Type*} [DecidableEq V]
private def Protected (A : V → V → Prop) (c : V → V → Fin 2) : Prop :=
  ∀ ⦃a b⦄, A a b → ∀ u, u ≠ a → u ≠ b → c a u = c a b → c b u ≠ c a b

private theorem pick (S T : Finset V) (P : V → Prop) [DecidablePred P]
    (h : T.card < (S.filter P).card) :
    ∃ u ∈ S, P u ∧ u ∉ T := by
  by_contra! hn
  have hsub : S.filter P ⊆ T := by
    intro u hu
    obtain ⟨hu, hp⟩ := mem_filter.mp hu
    exact hn u hu hp
  exact (Nat.not_lt_of_ge (card_le_card hsub)) h

private theorem small (S : Finset V) (A : V → V → Prop) [DecidableRel A]
    (c : V → V → Fin 2) (cs : ∀ x y, c x y = c y x)
    (irr : ∀ x, ¬ A x x) (prot : Protected A c)
    {a b d : V} (ha : a ∈ S) (hab : A a b) (had : A a d) (hbd : A b d)
    (same : c a b = c a d) :
    ∃ x ∈ S, (S.filter (A x)).card ≤ 4 := by
  classical
  by_contra! hi
  have nab : a ≠ b := by rintro rfl; exact irr _ hab
  have nad : a ≠ d := by rintro rfl; exact irr _ had
  have nbd : b ≠ d := by rintro rfl; exact irr _ hbd
  have opp := prot hab d nad.symm nbd.symm same.symm
  have outside (u : V) (ub : u ≠ b) (ud : u ≠ d) (ua : u ≠ a) :
      c a u ≠ c a b := by
    intro he
    have hb := prot hab u ua ub he
    have hd := prot had u ua ud (he.trans same)
    have hbu : c b u = c b d := by omega
    have hdu := prot hbd u ub ud hbu
    omega
  have bound (p q r s : V) : ({p,q,r,s} : Finset V).card ≤ 4 :=
    card_le_four
  obtain ⟨x, hx, hax, hxt⟩ := pick S {a,b,d,a} (A a)
    (lt_of_le_of_lt (bound ..) (hi a ha))
  obtain ⟨y, hy, hay, hyt⟩ := pick S {a,b,d,x} (A a)
    (lt_of_le_of_lt (bound ..) (hi a ha))
  obtain ⟨u, hu, hxu, hut⟩ := pick S {a,b,d,y} (A x)
    (lt_of_le_of_lt (bound ..) (hi x hx))
  simp only [mem_insert, mem_singleton, not_or] at hxt hyt hut
  have ux : u ≠ x := by rintro rfl; exact irr _ hxu
  have ox := outside x hxt.2.1 hxt.2.2.1 hxt.1
  have oy := outside y hyt.2.1 hyt.2.2.1 hyt.1
  have ou := outside u hut.2.1 hut.2.2.1 hut.1
  have eqxy : c a y = c a x := by omega
  have equx : c a u = c a x := by omega
  have equy : c a u = c a y := by omega
  have redxy := prot hax y hyt.1 hyt.2.2.2 eqxy
  have redxu := prot hax u hut.1 ux equx
  have redyu := prot hay u hut.1 hut.2.2.2 equy
  have he : c x y = c x u := by omega
  have hbad := prot hxu y hyt.2.2.2 (Ne.symm hut.2.2.2) he
  have hsym := cs u y
  omega
private def NoTri (S : Finset V) (A : V → V → Prop) : Prop :=
  ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, A a b ∧ A a d ∧ A b d

private theorem sparse (S : Finset V) (A : V → V → Prop) [DecidableRel A]
    (c : V → V → Fin 2) (cs : ∀ x y, c x y = c y x)
    (sy : ∀ {x y}, A x y → A y x) (irr : ∀ x, ¬ A x x)
    (prot : Protected A c) (ht : ¬ NoTri S A) :
    ∃ x ∈ S, (S.filter (A x)).card ≤ 4 := by
  classical
  obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd⟩ := Classical.not_not.mp ht
  by_cases h : c a b = c a d
  · exact small S A c cs irr prot ha ab ad bd h
  by_cases h' : c b a = c b d
  · exact small S A c cs irr prot hb (sy ab) bd ad h'
  apply small S A c cs irr prot hd (sy ad) (sy bd) ab
  rw [cs d a, cs d b]
  rw [cs b a] at h'
  omega

end Maple

theorem Submission.triangle_has_small_degree {n : ℕ} (C : Sym2 (Fin n) → Fin 2)
    (S : Finset (Fin n)) (A : Fin n → Fin n → Prop) [DecidableRel A]
    (sy : ∀ {x y}, A x y → A y x)
    (sub : ∀ {x y}, A x y → s(x,y) ∈ Erdos639.uncoveredEdges C)
    (ht : ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, A a b ∧ A a d ∧ A b d) :
    ∃ x ∈ S, (S.filter (A x)).card ≤ 4 := by
  apply Maple.sparse S A (fun x y => C s(x,y))
  · intro x y
    exact congrArg C (Sym2.eq_swap ..)
  · exact @sy
  · intro x hx
    exact (sub hx).1 (by simp)
  · intro a b h u ua ub h1 h2
    exact (sub h).2 a b rfl ⟨u,ua,ub,h1,h2⟩
  · exact fun h => h ht

namespace Maple
open Finset
variable {n : ℕ}
private noncomputable def family (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) := by
  classical
  exact S.sym2.filter (· ∈ Erdos639.uncoveredEdges C)

private def adj (C : Sym2 (Fin n) → Fin 2) (x y : Fin n) : Prop :=
  s(x,y) ∈ Erdos639.uncoveredEdges C

private theorem flip {C : Sym2 (Fin n) → Fin 2} {x y} (h : adj C x y) : adj C y x := by
  unfold adj at *
  rwa [show s(y,x) = s(x,y) from Sym2.eq_swap]

private theorem fam_mem (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) (x y : Fin n) :
    s(x,y) ∈ family C S ↔ (x ∈ S ∧ y ∈ S) ∧ adj C x y := by
  classical
  simp [family, adj]

private theorem erase_bound (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) (v : Fin n) :
    (family C S).card ≤ (family C (S.erase v)).card + (S.filter (adj C v)).card := by
  classical
  let D := S.filter (adj C v)
  have hs : family C S ⊆ family C (S.erase v) ∪ D.image (fun w => s(v,w)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      obtain ⟨⟨hx,hy⟩, ha⟩ := (fam_mem ..).mp he
      by_cases h : x = v
      · subst x
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,ha⟩,rfl⟩)
      by_cases h' : y = v
      · subst y
        exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,flip ha⟩,Sym2.eq_swap ..⟩)
      exact mem_union_left _ ((fam_mem ..).mpr ⟨⟨mem_erase.mpr ⟨h,hx⟩,mem_erase.mpr ⟨h',hy⟩⟩,ha⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

private theorem half_degree (S : Finset (Fin n)) (A : Fin n → Fin n → Prop) [DecidableRel A]
    (sy : ∀ {x y}, A x y → A y x) (nt : NoTri S A) (ne : S.Nonempty) :
    ∃ v ∈ S, (S.filter (A v)).card ≤ S.card / 2 := by
  classical
  by_contra! big
  obtain ⟨a,ha⟩ := ne
  have pos : 0 < (S.filter (A a)).card := by have := big a ha; omega
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨hb, ab⟩ := mem_filter.mp hb
  have dis : Disjoint (S.filter (A a)) (S.filter (A b)) := by
    apply disjoint_left.mpr
    intro d had hbd
    exact nt ⟨a,ha,b,hb,d,(mem_filter.mp had).1,ab,(mem_filter.mp had).2,(mem_filter.mp hbd).2⟩
  have hs : S.filter (A a) ∪ S.filter (A b) ⊆ S :=
    union_subset (filter_subset ..) (filter_subset ..)
  have hcard := card_le_card hs
  rw [card_union_of_disjoint dis] at hcard
  have := big a ha
  have := big b hb
  omega

private theorem quarter_step (k : ℕ) : k^2/4 + (k+1)/2 = (k+1)^2/4 := by
  obtain ⟨j,hj|hj⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
  all_goals subst k; ring_nf; omega


private theorem mantel (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) (nt : NoTri S (adj C)) :
    (family C S).card ≤ S.card^2/4 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨v,hv,hd⟩ := half_degree S (adj C) (@flip _ C) nt ne
      let T := S.erase v
      have ht : NoTri T (adj C) := by
        rintro ⟨a,ha,b,hb,d,hd',ab,ad,bd⟩
        exact nt ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,d,mem_of_mem_erase hd',ab,ad,bd⟩
      have hi := ih T (erase_ssubset hv) ht
      have hs : S.card = T.card + 1 := (card_erase_add_one hv).symm
      have he := erase_bound C S v
      change (family C S).card ≤ (family C T).card + _ at he
      rw [hs] at hd ⊢
      rw [← quarter_step]
      omega
    · have h : S = ∅ := not_nonempty_iff_eq_empty.mp ne
      subst S
      simp [family]

private theorem all_bound (C : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) :
    (family C S).card ≤ max (4*S.card) (S.card^2/4) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases nt : NoTri S (adj C)
    · exact (mantel C S nt).trans (le_max_right ..)
    obtain ⟨v,hv,hd⟩ := Submission.triangle_has_small_degree C S (adj C)
      (@flip _ C) (fun h => h) (Classical.not_not.mp nt)
    let T := S.erase v
    have hi := ih T (erase_ssubset hv)
    have hs : S.card = T.card + 1 := (card_erase_add_one hv).symm
    have he := erase_bound C S v
    change (family C S).card ≤ (family C T).card + _ at he
    rw [hs, ← quarter_step]
    by_cases h : T.card ≤ 7
    · have hq : T.card^2/4 ≤ 4*T.card := by
        have : T.card * T.card ≤ 16*T.card := by nlinarith [Nat.mul_le_mul_right T.card (show T.card ≤ 16 by omega)]
        rw [pow_two]
        omega
      omega
    · omega

end Maple

theorem Submission.result : type_of% @Erdos639.erdos_639 := by
  classical
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  intro C
  have hb := Maple.all_bound C Finset.univ
  have he : (Maple.family C Finset.univ : Set (Sym2 (Fin n))) = Erdos639.uncoveredEdges C := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp [Maple.family, Erdos639.uncoveredEdges]
  change (Erdos639.uncoveredEdges C).ncard ≤ _
  rw [← he, Set.ncard_coe_finset]
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  have h : 4*n ≤ n^2/4 := by
    have := Nat.mul_le_mul_right n hn
    rw [pow_two]
    omega
  rwa [max_eq_right h] at hb
