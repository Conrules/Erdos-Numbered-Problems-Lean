import ErdosGraph3.BipartiteMomentNumber

/-!
# Independent colour constraints on disjoint rectangles

Count completions directly by injecting each constrained
colouring together with arbitrary replacement colours into
the space of all colourings of unordered pairs.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

/-- Colour the diagonal too. It does not enter a disjoint rectangle. -/
abbrev Paint (V I : Type) := Sym2 V → I

variable [Fintype V] [Fintype I]

def prescribed (S : Finset (Sym2 V)) (i : I) :=
  univ.filter (fun f : Paint V I => ∀ e ∈ S, f e = i)

theorem choices (S : Finset (Sym2 V)) (i : I) :
    #(prescribed S i) * Fintype.card I ^ #S ≤ Fintype.card (Paint V I) := by
  let fill (p : prescribed S i × (S → I)) (e : Sym2 V) : I :=
    if u : e ∈ S then p.2 ⟨e,u⟩ else p.1.val e
  have h : Function.Injective fill := by
    rintro ⟨f,g⟩ ⟨a,b⟩ q
    apply Prod.ext
    · apply Subtype.ext
      funext e
      by_cases v : e ∈ S
      · exact ((mem_filter.mp f.property).2 e v).trans ((mem_filter.mp a.property).2 e v).symm
      simpa only [fill,dif_neg v] using congrFun q e
    funext e
    simpa only [fill,dif_pos e.property] using congrFun q e.val
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using
    Fintype.card_le_of_injective fill h

def edges (A B : Finset V) := (A ×ˢ B).image (fun p => s(p.1,p.2))

omit [Fintype V] in
lemma edges_card (e : Disjoint A B) : #(edges A B) = #A * #B := by
  rw [edges,card_image_of_injOn,card_product]
  intro p u q v h
  rcases Sym2.mk_eq_mk_iff.mp h with a | a
  · exact a
  subst p
  exact (Finset.disjoint_left.mp e (mem_product.mp u).1 (mem_product.mp v).2).elim

#print axioms choices
#print axioms edges_card
end Bounds558.Sample
