import ErdosGraph3.Q3Grid
import ErdosGraph3.CubeAdjacency
import ErdosGraph3.PackCommon

/-!
# The three-dimensional cube as a bipartite graph

Use the Boolean-vector cube definition shared with problem 86. Its two
parity classes have four elements each. In opposite classes the sole
missing neighbour is the bitwise complement, assigned the same index.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

open SimpleGraph
abbrev Q3 := Bounds86.cube 3

def label : Bool → Bool → Bool → Fin 4 ⊕ Fin 4
  | false,false,false => .inl 0
  | true,true,false => .inl 1
  | true,false,true => .inl 2
  | false,true,true => .inl 3
  | true,true,true => .inr 0
  | false,false,true => .inr 1
  | false,true,false => .inr 2
  | true,false,false => .inr 3

def linked : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → Bool
  | .inl i,.inr j => decide (i ≠ j)
  | .inr j,.inl i => decide (i ≠ j)
  | _,_ => false

def index (x : Fin 3 → Bool) := label (x 0) (x 1) (x 2)

lemma distinct_labels : ∀ a b c d e f : Bool, label a b c = label d e f →
    a = d ∧ b = e ∧ c = f := by decide

lemma index_inj : Function.Injective index := by
  intro x y h
  obtain ⟨u,v,w⟩ := distinct_labels _ _ _ _ _ _ h
  funext i
  fin_cases i
  · exact u
  · exact v
  · exact w

def word (a b c : Bool) (i : Fin 3) : Bool := if i = 0 then a else if i = 1 then b else c

lemma code_edges : ∀ a b c d e f : Bool,
    #(univ.filter fun i => word a b c i ≠ word d e f i) = 1 →
    linked (label a b c) (label d e f) = true := by decide

lemma linked_of_adj {x y : Fin 3 → Bool} (h : Q3.Adj x y) :
    linked (index x) (index y) = true := by
  have e (u : Fin 3 → Bool) : word (u 0) (u 1) (u 2) = u := by
    funext i
    fin_cases i <;> simp [word]
  apply code_edges
  simp_rw [e]
  exact h

variable {V : Type*} {G : SimpleGraph V}

theorem cube_of_arrays (u v : Fin 4 → V) (i : Function.Injective u) (j : Function.Injective v)
    (dis : ∀ a b, u a ≠ v b) (edges : ∀ a b, a ≠ b → G.Adj (u a) (v b)) : Q3 ⊑ G := by
  let f := Sum.elim u v
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (i h)
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · exact congrArg Sum.inr (j h)
  have hom : ∀ a b, linked a b = true → G.Adj (f a) (f b) := by
    rintro (a|a) (b|b) h
    · simp [linked] at h
    · exact edges _ _ (of_decide_eq_true h)
    · exact (edges _ _ (of_decide_eq_true h)).symm
    · simp [linked] at h
  exact ⟨⟨⟨f ∘ index,fun e => hom _ _ (linked_of_adj e)⟩,inj.comp index_inj⟩⟩

theorem cube_inside : Q3 ⊑ Packing.completePair 4 4 :=
  cube_of_arrays Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ h => by cases h) (fun _ _ _ => by simp [Packing.completePair,completeBipartiteGraph])

#print axioms cube_of_arrays
#print axioms cube_inside
end Bounds567.Cube
