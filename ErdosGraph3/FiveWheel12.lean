import ErdosGraph3.FiveHostGraph
import ErdosGraph3.FiveWheel12Entries
import ErdosGraph3.FiveWheel12Patterns
import ErdosGraph3.FiveCore

/-!
# Erdős 811, K5 minus two disjoint edges

The bound counts ordered tuples of five distinct vertices admitting
a rainbow copy in some order. It applies to any completely balanced
colouring using at least 12 colours. The graph statement additionally
allows taking subgraphs and adjoining leaves or isolated vertices,
with the palette size equal to the final edge count.
-/

namespace Bounds811.Five.Wheel12
open Finset Filter SimpleGraph
open scoped Classical

theorem certified : data.Checked 12 .wheel factor :=
  data.checked 12 .wheel zero fresh entries patterns

variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

theorem count (hm : 12 ≤ m) (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ 418 * (Fintype.card V + #(Host.wheel.witnesses c)) := by
  simpa only [Host.loss,factor,reduceCtorEq,if_false] using
    Host.count (den := factor) (certified.works hm) (by omega) h

theorem fraction [Nonempty V] (hm : 12 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 5 ≤ 425 * #(Host.wheel.witnesses c) := by
  have small : 13 ≤ Fintype.card V := (Nat.succ_le_succ hm).trans (initial_order h hd)
  have a := Nat.mul_le_mul_right (Fintype.card V) (Nat.pow_le_pow_left small 4)
  rw [← pow_succ,show 4+1 = 5 from rfl] at a
  have b := count hm h
  omega

theorem rainbow [Nonempty V] (hm : 12 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Host.wheel.Contains c :=
  Host.from_rigid h certified hm (by omega) (by decide)
    ((by decide : factor < (13:ℕ)^4).trans_le
      (Nat.pow_le_pow_left ((Nat.succ_le_succ hm).trans (initial_order h hd)) 4))

theorem graph {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (hm : 12 ≤ G.edgeSet.ncard) (fit : Host.wheel.Fits G B) (build : Grows G B univ) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  have : NeZero G.edgeSet.ncard := ⟨by omega⟩
  exact Host.graph certified hm fit build rfl

#print axioms count
#print axioms fraction
#print axioms rainbow
#print axioms graph
end Bounds811.Five.Wheel12
