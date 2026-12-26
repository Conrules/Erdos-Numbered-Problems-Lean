import ErdosGraph3.FiveNineEntries
import ErdosGraph3.FiveNinePatterns
import ErdosGraph3.FiveCore

/-!
# Erdős 811, nine colours

Every completely balanced colouring of positive degree contains at
least n^4 / 166 ordered rainbow copies of K4. We deduce the balanced
rainbow property for all nine-edge graphs grown from any four vertices
by additions with at most one previously present neighbour.
-/

noncomputable section
namespace Bounds811
open Finset Filter SimpleGraph
open scoped Classical

namespace Five.Nine

theorem certificate : data.Valid 142 := data.combine margins entries patterns

variable {V : Type*} [Fintype V] [Nonempty V] {c : V → V → Fin 9} {d : ℕ}

theorem count_bound (h : Balanced c d) :
    Fintype.card V ^ 4 ≤ 142 * (Fintype.card V + #(labelled c)) :=
  count (den := 142) certificate (by decide) h

theorem fraction (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 4 ≤ 166 * #(labelled c) :=
  density (den := 142) certificate (by decide) (by decide) (by decide) (by decide) h hd

theorem rainbow (h : Balanced c d) (hd : 0 < d) :
    ∃ x y z w : V, [x,y,z,w].Nodup ∧
      [c x y,c x z,c x w,c y z,c y w,c z w].Nodup :=
  core (den := 142) (k := 166) certificate (by decide) (by decide) (by decide) (by decide) h hd

end Five.Nine

theorem erdos811_nine {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (sz : #B = 4) (build : Grows G B univ) (edges : G.edgeSet.ncard = 9) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) :=
  Five.graph (den := 142) (k := 166) Five.Nine.certificate (by decide) (by decide)
    (by decide) sz build edges

#print axioms Five.Nine.certificate
#print axioms Five.Nine.fraction
#print axioms Five.Nine.rainbow
#print axioms erdos811_nine
end Bounds811
