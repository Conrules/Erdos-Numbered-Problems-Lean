import ErdosGraph3.CrownAlternative
import ErdosGraph3.Q3Bits

/-!
# Recognizing the full cube at twelve edges

A bipartite graph on eight vertices with twelve edges
has a vertex of degree at most two or is a copy of Q₃.
The dichotomy yields a lower bound by the smaller of
two concrete extremal quantities.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds567.Cube
open scoped ENat
variable {n : ℕ} {H : SimpleGraph (Fin 8)} {A : Finset (Fin 8)}

lemma Near.contains (h : Near H A) (s : #A = 4) : Q3 ⊑ H := by
  let f : Fin 4 ≃ A := Fintype.equivOfCardEq (by simpa using s.symm)
  let u (i) := (f i).val
  have d : Function.Injective u := Subtype.val_injective.comp f.injective
  have a (i) : u i ∈ A := (f i).property
  have b (i) : h.mate (u i) ∉ A := fun e => (h.side _).mp e (a i)
  refine cube_of_arrays u (h.mate ∘ u) d (h.involutive.injective.comp d)
    (fun i j => ne_of_mem_of_not_mem (a i) (b j)) ?_
  intro i j e
  rw [Function.comp_apply,h.link (a i) (b j),h.involutive _]
  exact d.ne e

theorem recognize (v : H.edgeSet.ncard = 12) (h : H ≤ across A) (b : ∀ x, 3 ≤ D H x) :
    Q3 ⊑ H := by
  have u := assemble (d := 3) (by decide) (by decide) v h b
  have r := regular (show 2*H.edgeSet.ncard = 8*3 by omega) b
  have z := balanced h r
  exact u.contains (by omega)

theorem compare_twelve (hn : sufficientOrder 8 ≤ n) :
    minExtremalNumber n 7 10 ≤ minExtremalNumber n 8 12 ∨
    (extremalNumber n Q3 : ℕ∞) ≤ minExtremalNumber n 8 12 := by
  obtain ⟨J,e,f⟩ := minimum n (k := 8) (l := 12) (by decide)
  by_cases b : ∀ x, 3 ≤ D J x
  · obtain ⟨A,h⟩ := Cut.optimal_cut (by decide) hn (by decide) f.le
    right
    rw [← f]
    exact_mod_cast (recognize e h b).extremalNumber_le
  push Not at b
  obtain ⟨x,r⟩ := b
  left
  rw [← f]
  exact Fan.delete_vertex n J x (by omega)

#print axioms Near.contains
#print axioms recognize
#print axioms compare_twelve
end Bounds766.Crown
