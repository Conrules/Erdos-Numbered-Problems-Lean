import ErdosGraph3.ThetaPathPattern

/-!
# A small set meeting every route

For fixed distinct endpoints, a maximum collection of paths with
disjoint interiors has fewer than t paths. The union of their
interiors meets every available path.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def Pack (G : SimpleGraph V) (x y : V) (S : Finset (V × V)) :=
  (∀ p ∈ S, Route G x y p) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Separate p q

def Block (G : SimpleGraph V) (x y : V) (A : Finset V) : Prop :=
  ∀ ⦃a b⦄, Route G x y (a,b) → a ∈ A ∨ b ∈ A

omit [Fintype V] in
lemma reverse (h : Separate p q) : Separate q p :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

omit [Fintype V] in
lemma Pack.add (h : Pack G x y S) (v : Route G x y p)
    (s : ∀ q ∈ S, Separate p q) : Pack G x y (insert p S) := by
  refine ⟨?_,?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|r
    · exact v
    exact h.1 q r
  intro q hq r hr qr
  rcases mem_insert.mp hq with rfl|t <;> rcases mem_insert.mp hr with rfl|u
  · exact (qr rfl).elim
  · exact s _ u
  · exact reverse (s _ t)
  exact h.2 _ t _ u qr

omit [Fintype V] in
lemma Pack.bound (h : Pack G x y S) (xy : x ≠ y) (no : ¬theta t ⊑ G) : #S < t := by
  by_contra! n
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact n)
  apply no
  refine routes_copy xy (fun i => (f i).val) (fun i => h.1 _ (f i).property) ?_
  intro i j ne
  exact h.2 _ (f i).property _ (f j).property (fun e => ne (f.injective (Subtype.ext e)))

theorem blocking (no : ¬theta t ⊑ G) (xy : x ≠ y) :
    ∃ A : Finset V, #A ≤ 2*t ∧ Block G x y A := by
  let C := (univ : Finset (V × V)).powerset.filter (Pack G x y)
  have e : (∅ : Finset (V × V)) ∈ C := by simp [C,Pack]
  obtain ⟨S,hS,top⟩ := exists_max_image C card ⟨∅,e⟩
  have h := (mem_filter.mp hS).2
  let A := S.image Prod.fst ∪ S.image Prod.snd
  refine ⟨A,?_,?_⟩
  · have u : #A ≤ #S+#S := (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    have v := h.bound xy no
    omega
  intro a b r
  by_contra! miss
  have w : ∀ q ∈ S, Separate (a,b) q := by
    intro q hq
    have l := (show q.1 ∈ A from mem_union_left _ (mem_image_of_mem Prod.fst hq))
    have m := (show q.2 ∈ A from mem_union_right _ (mem_image_of_mem Prod.snd hq))
    exact ⟨(ne_of_mem_of_not_mem l miss.1).symm,(ne_of_mem_of_not_mem m miss.1).symm,
      (ne_of_mem_of_not_mem l miss.2).symm,(ne_of_mem_of_not_mem m miss.2).symm⟩
  have d : (a,b) ∉ S := fun g => (w _ g).1 rfl
  have f : insert (a,b) S ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h.add r w⟩
  have q := top _ f
  rw [card_insert_of_notMem d] at q
  omega

#print axioms Pack.bound
#print axioms blocking
end Bounds766.Theta
