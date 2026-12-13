import FormalConjectures.ErdosProblems.«1098»
/-! # A clique bound for the non-commuting graph

The proof extracts an unbounded set in which every vertex has bounded
neighborhood, then builds pairs commuting across indices. Their prefix
products give an infinite clique.
-/
open Erdos1098
namespace Maple
variable {G : Type*} [Group G]

def pref (a : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => pref a n * a n

lemma pref_comm (a : ℕ → G) (z : G) (n : ℕ)
    (h : ∀ i < n, Commute (a i) z) : Commute (pref a n) z := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).mul_left (h n (by omega))

lemma strip {u v z : G} (h : Commute u z) (h' : Commute u (v*z)) :
    Commute u v := by
  change u * v = v * u
  suffices e : (u*v)*z = (v*u)*z by exact mul_right_cancel e
  calc
    u * v * z = u * (v * z) := mul_assoc .. 
    _ = (v * z) * u := h'.eq
    _ = (v * u) * z := by rw [mul_assoc, ← h.eq, ← mul_assoc]

lemma strip_two {p u v : G} (hu : Commute p u) (hv : Commute p v)
    (h : Commute (p*u) (p*v)) : Commute u v := by
  have hc : Commute (p*u) v := by
    have h1 := h
    rw [hv.eq] at h1
    exact strip ((Commute.refl p).mul_left hu.symm) h1
  have h2 := hc.symm
  rw [hu.eq] at h2
  exact (strip hv.symm h2).symm

/-- Independent noncommuting pairs yield an infinite clique. -/
theorem crossing (a b : ℕ → G) (bad : ∀ n, ¬Commute (a n) (b n))
    (haa : ∀ i j, i < j → Commute (a i) (a j))
    (hab : ∀ i j, i ≠ j → Commute (a i) (b j))
    (hbb : ∀ i j, i < j → Commute (b i) (b j)) :
    ∃ s : Set G, s.Infinite ∧ (nonCommutingGraph G).IsClique s := by
  let x := fun n => pref a n * b n
  have hxA : ∀ i j, i < j → Commute (x i) (a j) := by
    intro i j hij
    exact (pref_comm a (a j) i (fun k hk => haa k j (by omega))).mul_left
      (hab j i (by omega)).symm
  have hxB : ∀ i j, i < j → Commute (x i) (b j) := by
    intro i j hij
    exact (pref_comm a (b j) i (fun k hk => hab k j (by omega))).mul_left (hbb i j hij)
  have hprefix : ∀ i d, ¬Commute (x i) (pref a (i+1+d)) := by
    intro i d
    induction d with
    | zero =>
      exact fun h => bad i (strip_two (pref_comm a (b i) i (fun k hk => hab k i (by omega)))
        (pref_comm a (a i) i (fun k hk => haa k i hk)) h).symm
    | succ d ih =>
      exact fun h => ih (strip (hxA i (i+1+d) (by omega)) h)
  have ltbad (i j : ℕ) (hij : i < j) : ¬Commute (x i) (x j) := by
    obtain ⟨d, rfl⟩ : ∃ d, j = i+1+d := ⟨j-(i+1), by omega⟩
    exact fun h => hprefix i d (strip (hxB _ _ hij) h)
  have nebad (i j : ℕ) (hij : i ≠ j) : ¬Commute (x i) (x j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ltbad _ _ h
    · exact fun hh => ltbad _ _ h hh.symm
  have hinj : Function.Injective x := by
    intro i j h
    by_contra hij
    apply nebad _ _ hij
    simpa only [h] using Commute.refl (x j)
  refine ⟨Set.range x, Set.infinite_range_of_injective hinj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  exact nebad i j (fun e => h (congrArg x e))
def Bdd (A : Set G) : Prop := ∃ n : ℕ, ∀ s : Finset G, (↑s : Set G) ⊆ A →
    (nonCommutingGraph G).IsClique (↑s : Set G) → s.card ≤ n

lemma bdd_union {A B : Set G} (ha : Bdd A) (hb : Bdd B) : Bdd (A ∪ B) := by
  classical
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m+n, ?_⟩
  intro s hs hc
  let t := s.filter (· ∈ A)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have h1 := hm t (by intro x hx; exact (Finset.mem_filter.mp hx).2) (by
    intro x hx y hy hxy
    exact hc (ht hx) (ht hy) hxy)
  have h2 := hn (s \ t) (by
    intro x hx
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    exact (hs hxs).resolve_left (fun hxa => hxt (Finset.mem_filter.mpr ⟨hxs,hxa⟩)))
    (by
      intro x hx y hy hxy
      exact hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy)
  have e := Finset.card_sdiff_add_card_eq_card ht
  omega

lemma bdd_mono {A B : Set G} (h : A ⊆ B) (hb : Bdd B) : Bdd A := by
  obtain ⟨n, hn⟩ := hb
  exact ⟨n, fun s hs hc => hn s (hs.trans h) hc⟩

/-- Repeatedly taking an unbounded neighborhood would produce an infinite clique. -/
lemma find_core (H : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite)
    (hG : ¬ Bdd (Set.univ : Set G)) :
    ∃ A : Set G, ¬ Bdd A ∧ ∀ x ∈ A, Bdd {z ∈ A | ¬ Commute x z} := by
  classical
  by_contra! hh
  let L := {S : Set G // ¬ Bdd S}
  have hstep (S : L) : ∃ x ∈ S.val, ¬ Bdd {z ∈ S.val | ¬ Commute x z} :=
    hh S.val S.property
  choose x hx hnx using hstep
  let f (S : L) : L := ⟨{z ∈ S.val | ¬ Commute (x S) z}, hnx S⟩
  let T (n : ℕ) : L := Nat.rec (motive := fun _ => L) ⟨Set.univ,hG⟩ (fun _ s => f s) n
  let v (n : ℕ) := x (T n)
  have step (n : ℕ) : (T (n+1)).val = {z ∈ (T n).val | ¬ Commute (v n) z} := rfl
  have hm : Antitone (fun n => (T n).val) := antitone_nat_of_succ_le (fun n => by
    rw [step]
    exact fun _ h => h.1)
  have hbad (i j : ℕ) (hij : i < j) : ¬Commute (v i) (v j) := by
    have hh : v j ∈ (T (i+1)).val := hm (show i+1 ≤ j by omega) (hx (T j))
    rw [step] at hh
    exact hh.2
  have hne (i j : ℕ) (hij : i ≠ j) : ¬Commute (v i) (v j) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hbad _ _ h
    · exact fun hh => hbad _ _ h hh.symm
  have hinj : Function.Injective v := by
    intro i j h
    by_contra hi
    apply hne _ _ hi
    simpa only [h] using Commute.refl (v j)
  apply Set.infinite_range_of_injective hinj (H _ ?_)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  exact hne i j (fun e => h (congrArg v e))
/-- Within the set from `find_core`, centralizing finitely many of its
members preserves the existence of arbitrarily large finite cliques. -/
theorem total (H : ∀ s : Set G, (nonCommutingGraph G).IsClique s → s.Finite) :
    Bdd (Set.univ : Set G) := by
  classical
  by_contra hG
  obtain ⟨A,hu,hn⟩ := find_core H hG
  let R (t : Finset G) := {z ∈ A | ∀ g ∈ t, g ∈ A → Commute g z}
  have hur (t : Finset G) : ¬ Bdd (R t) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa [R] using hu
    | @insert x t hxt ih =>
      intro hb
      by_cases hx : x ∈ A
      · apply ih (bdd_mono _ (bdd_union hb (hn x hx)))
        intro z hz
        by_cases hc : Commute x z
        · left
          refine ⟨hz.1, ?_⟩
          intro g hg hga
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact hc
          · exact hz.2 g hg hga
        · exact Or.inr ⟨hz.1,hc⟩
      · apply ih (bdd_mono _ hb)
        intro z hz
        refine ⟨hz.1, ?_⟩
        intro g hg hga
        rcases Finset.mem_insert.mp hg with rfl|hg
        · exact (hx hga).elim
        · exact hz.2 _ hg hga
  have hchoose (t : Finset G) : ∃ p : G × G,
      p.1 ∈ R t ∧ p.2 ∈ R t ∧ ¬Commute p.1 p.2 := by
    by_contra! hbad
    apply hur t
    refine ⟨1, fun s hs hc => Finset.card_le_one.mpr ?_⟩
    intro a ha b hb
    by_contra hn
    exact hc ha hb hn (hbad (a,b) (hs ha) (hs hb))
  choose pick hp using hchoose
  let T : ℕ → Finset G := Nat.rec ∅ (fun _ t => insert (pick t).1 (insert (pick t).2 t))
  have Tsucc (n : ℕ) : T (n+1) = insert (pick (T n)).1 (insert (pick (T n)).2 (T n)) := rfl
  have hm : Monotone T := monotone_nat_of_le_succ (fun n => by
    intro g hg
    rw [Tsucc]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hg))
  let a := fun n => (pick (T n)).1
  let b := fun n => (pick (T n)).2
  have ha (i j : ℕ) (hij : i < j) : a i ∈ T j := by
    apply hm (show i + 1 ≤ j by omega)
    rw [Tsucc]
    exact Finset.mem_insert_self ..
  have hb (i j : ℕ) (hij : i < j) : b i ∈ T j := by
    apply hm (show i + 1 ≤ j by omega)
    rw [Tsucc]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hab (i j : ℕ) (hij : i ≠ j) : Commute (a i) (b j) := by
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact (hp (T j)).2.1.2 _ (ha _ _ hlt) (hp (T i)).1.1
    · exact ((hp (T i)).1.2 _ (hb _ _ hlt) (hp (T j)).2.1.1).symm
  obtain ⟨s, hs, hc⟩ := crossing a b (fun n => (hp (T n)).2.2)
    (fun i j hlt => (hp (T j)).1.2 _ (ha _ _ hlt) (hp (T i)).1.1) hab
    (fun i j hlt => (hp (T j)).2.1.2 _ (hb _ _ hlt) (hp (T i)).2.1.1)
  exact hs (H s hc)

end Maple

theorem Submission.result : type_of% @Erdos1098.erdos_1098 := by
  intro G inst H
  obtain ⟨n, hn⟩ := Maple.total H
  exact ⟨n, fun s hc => hn s (Set.subset_univ _) hc⟩