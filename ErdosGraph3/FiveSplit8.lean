import ErdosGraph3.FiveHostGraph
import ErdosGraph3.FiveSplit8Entries
import ErdosGraph3.FiveSplit8Patterns

/-!
# Erdős 811, K5 minus the disjoint union of P3 and K2

The bound counts ordered tuples of five distinct vertices admitting
a rainbow copy in some order. It applies to any completely balanced
colouring using at least 8 colours. The graph statement additionally
allows taking subgraphs and adjoining leaves or isolated vertices,
with the palette size equal to the final edge count.
-/

namespace Bounds811.Five.Split8
open Finset Filter SimpleGraph
open scoped Classical

theorem certified : data.Checked 8 .split factor :=
  data.checked 8 .split zero fresh entries patterns

variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

theorem count (hm : 8 ≤ m) (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ 1267 * (6 * Fintype.card V ^ 4 + #(Host.split.witnesses c)) := by
  simpa only [Host.loss,factor,if_true] using
    Host.count (den := factor) (certified.works hm) (by omega) h

theorem rainbow (hm : 8 ≤ m) (h : Balanced c d) (size : 7603 ≤ Fintype.card V) :
    Host.split.Contains c :=
  Host.from_large h certified hm (by omega) (by unfold factor; omega)

theorem graph {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (hm : 8 ≤ G.edgeSet.ncard) (fit : Host.split.Fits G B) (build : Grows G B univ) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  have : NeZero G.edgeSet.ncard := ⟨by omega⟩
  exact Host.graph certified hm fit build rfl

#print axioms count
#print axioms rainbow
#print axioms graph
end Bounds811.Five.Split8
