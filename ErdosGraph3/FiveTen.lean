import ErdosGraph3.FiveTenEntries
import ErdosGraph3.FiveTenPatterns
import ErdosGraph3.FiveCore

/-!
# Erdős 811, ten colours

Every completely balanced colouring of positive degree contains at
least n^4 / 42 ordered rainbow copies of K4. We deduce the balanced
rainbow property for all ten-edge graphs grown from any four vertices
by additions with at most one previously present neighbour.
-/

noncomputable section
namespace Bounds811
open Finset Filter SimpleGraph
open scoped Classical

namespace Five.Ten

theorem certificate : data.Valid 40 := data.combine margins entries patterns

variable {V : Type*} [Fintype V] [Nonempty V] {c : V → V → Fin 10} {d : ℕ}

theorem count_bound (h : Balanced c d) :
    Fintype.card V ^ 4 ≤ 40 * (Fintype.card V + #(labelled c)) :=
  count (den := 40) certificate (by decide) h

theorem fraction (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 4 ≤ 42 * #(labelled c) :=
  density (den := 40) certificate (by decide) (by decide) (by decide) (by decide) h hd

theorem rainbow (h : Balanced c d) (hd : 0 < d) :
    ∃ x y z w : V, [x,y,z,w].Nodup ∧
      [c x y,c x z,c x w,c y z,c y w,c z w].Nodup :=
  core (den := 40) (k := 42) certificate (by decide) (by decide) (by decide) (by decide) h hd

end Five.Ten

theorem erdos811_ten {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (sz : #B = 4) (build : Grows G B univ) (edges : G.edgeSet.ncard = 10) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) :=
  Five.graph (den := 40) (k := 42) Five.Ten.certificate (by decide) (by decide)
    (by decide) sz build edges

#print axioms Five.Ten.certificate
#print axioms Five.Ten.fraction
#print axioms Five.Ten.rainbow
#print axioms erdos811_ten
end Bounds811
