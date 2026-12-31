import ErdosGraph3.CubeFibresGrid

/-!
# A sufficient condition for excluding the cube

The six-cycle test can be checked on one pair of fibres
at a time. It also covers a loop in the base, when the two
projected triples are in a single fibre.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {V U : Type*} {G : SimpleGraph V} {π : V → U}
  {a b c d x y z w : V} {i j k l : Fin 4}

open Bounds766.Seven

def Three (π : V → U) : Prop :=
  ∀ r : Fin 4 → V, Function.Injective r → ¬All (π ∘ r)

def Triple (π : V → U) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ π a = π b ∧ π a = π c

def SixFree (π : V → U) (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c x y z⦄, Triple π a b c → Triple π x y z →
    G.Adj a y → G.Adj a z → G.Adj b x → G.Adj b z → G.Adj c x → G.Adj c y → False

lemma triple_of_same {f : Fin 4 → V} (p : Function.Injective f)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (h : Same (π ∘ f) i j k) :
    Triple π (f i) (f j) (f k) :=
  ⟨p.ne ij,p.ne ik,p.ne jk,h⟩

theorem project (t : Three π) (c : Collapses π G) (b : SixFree π G) :
    ¬ Q3 ⊑ G := by
  rintro ⟨φ⟩
  let r := φ ∘ evenWord
  let s := φ ∘ oddWord
  have a : Function.Injective r := φ.injective.comp even_inj
  have d : Function.Injective s := φ.injective.comp odd_inj
  have e (i j : Fin 4) (h : i ≠ j) : G.Adj (r i) (s j) := φ.toHom.map_rel' (cross h)
  have f (i j k l : Fin 4) (g : i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l) :
      π (r i) = π (r j) ∨ π (s k) = π (s l) :=
    c (e i k g.1) (e j k g.2.1) (e i l g.2.2.1) (e j l g.2.2.2)
  obtain ⟨i,j,k,ij,ik,jk,u,v⟩ := faces (t r a) (t s d)
    (f 0 1 2 3 (by decide)) (f 0 2 1 3 (by decide)) (f 0 3 1 2 (by decide))
    (f 1 2 0 3 (by decide)) (f 1 3 0 2 (by decide)) (f 2 3 0 1 (by decide))
  exact b (triple_of_same a ij ik jk u) (triple_of_same d ij ik jk v)
    (e i j ij) (e i k ik) (e j i ij.symm) (e j k jk) (e k i ik.symm) (e k j jk.symm)

#print axioms triple_of_same
#print axioms project
end Bounds576
