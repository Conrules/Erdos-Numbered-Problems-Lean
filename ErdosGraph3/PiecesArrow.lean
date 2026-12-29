import ErdosGraph3.SizeCore

/-!
# Erdős 568, Ramsey estimates on pieces

Arrow P J n expresses R(P,J) ≤ n using ordinary, not induced,
copies. The clique test yields a supply of arbitrary target pieces
on every subset of the host. All vertex sets can have different
types. See https://www.erdosproblems.com/568 and
google-deepmind/formal-conjectures, ErdosProblems/568.lean.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

def Arrow (P : SimpleGraph U) (J : SimpleGraph W) (n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), P ⊑ G ∨ J ⊑ Gᶜ

def Quadratic (P : SimpleGraph U) (c : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → Arrow P (⊤ : SimpleGraph (Fin n)) (c*n^2)

def Supply (H : SimpleGraph W) (R : SimpleGraph V) (A : Finset W)
    (cost : Finset W → ℕ) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ∀ Y : Finset V, cost T ≤ #Y → Fits H R T Y

lemma Arrow.place (h : Arrow P H n) (no : ¬ P ⊑ R) (sz : n ≤ #Y) :
    ∃ f : W ↪ V, (∀ x, f x ∈ Y) ∧ ∀ x y, H.Adj x y → ¬R.Adj (f x) (f y) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card Y by simpa)
  let g : Fin n ↪ V := e.trans (Function.Embedding.subtype (· ∈ Y))
  have out : ¬ P ⊑ R.comap g := by
    rintro ⟨f⟩
    have a : SimpleGraph.Copy (R.comap g) R := ⟨⟨g,fun h => h⟩,g.injective⟩
    exact no ⟨a.comp f⟩
  obtain ⟨f⟩ := (h _).resolve_left out
  refine ⟨⟨fun x => g (f x),g.injective.comp f.injective⟩,
    fun x => (e (f x)).property,fun x y a => ?_⟩
  exact (f.toHom.map_adj a).2

lemma place_piece [Nonempty V] {J : SimpleGraph T} (h : Arrow P J n)
    (cover : ∀ x y : T, H.Adj x y → J.Adj x y)
    (no : ¬ P ⊑ R) (sz : n ≤ #Y) : Fits H R T Y := by
  obtain ⟨f,inside,blue⟩ := h.place no sz
  let g (x : W) := if hx : x ∈ T then f ⟨x,hx⟩ else Classical.arbitrary V
  have on (x) (hx : x ∈ T) : g x = f ⟨x,hx⟩ := dif_pos hx
  refine ⟨g,?_,?_,?_⟩
  · intro x hx y hy e
    rw [on x hx,on y hy] at e
    exact congrArg Subtype.val (f.injective e)
  · intro x hx
    rw [on x hx]
    exact inside _
  intro x hx y hy a
  rw [on x hx,on y hy]
  exact blue _ _ (cover _ _ a)

lemma Quadratic.supply [Nonempty V] (h : Quadratic P c) (no : ¬ P ⊑ R)
    (H : SimpleGraph W) (A : Finset W) : Supply H R A (fun T => c*(#T)^2) := by
  intro T _ ne Y sz
  have a : Arrow P (⊤ : SimpleGraph T) (c*(#T)^2) := by
    intro G
    rcases h (#T) (card_pos.mpr ne) G with p|g
    · exact Or.inl p
    obtain ⟨f⟩ := g
    let e := Fintype.equivFinOfCardEq (show Fintype.card T = #T by simp)
    have j : SimpleGraph.Copy (⊤ : SimpleGraph T) (⊤ : SimpleGraph (Fin (#T))) :=
      ⟨⟨e,fun hx => e.injective.ne hx⟩,e.injective⟩
    exact Or.inr ⟨f.comp j⟩
  exact place_piece a (fun _ _ a => fun e => a.ne (congrArg Subtype.val e)) no sz

#print axioms Arrow.place
#print axioms place_piece
#print axioms Quadratic.supply
end Bounds568
