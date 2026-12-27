import ErdosGraph3.FiveHostGraph
import ErdosGraph3.FiveFork10Entries
import ErdosGraph3.FiveFork10Patterns
import ErdosGraph3.FiveCore

/-!
# Erdős 811, K5 minus two adjacent edges

The bound counts ordered tuples of five distinct vertices admitting
a rainbow copy in some order. It applies to any completely balanced
colouring using at least 10 colours. The graph statement additionally
allows taking subgraphs and adjoining leaves or isolated vertices,
with the palette size equal to the final edge count.
-/

namespace Bounds811.Five.Fork10
open Finset Filter SimpleGraph
open scoped Classical

theorem certified : data.Checked 10 .fork factor :=
  data.checked 10 .fork zero fresh entries patterns

variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

theorem count (hm : 10 ≤ m) (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ 1209 * (Fintype.card V + #(Host.fork.witnesses c)) := by
  simpa only [Host.loss,factor,reduceCtorEq,if_false] using
    Host.count (den := factor) (certified.works hm) (by omega) h

theorem fraction [Nonempty V] (hm : 10 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 5 ≤ 1318 * #(Host.fork.witnesses c) := by
  have small : 11 ≤ Fintype.card V := (Nat.succ_le_succ hm).trans (initial_order h hd)
  have a := Nat.mul_le_mul_right (Fintype.card V) (Nat.pow_le_pow_left small 4)
  rw [← pow_succ,show 4+1 = 5 from rfl] at a
  have b := count hm h
  omega

theorem rainbow [Nonempty V] (hm : 10 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Host.fork.Contains c :=
  Host.from_rigid h certified hm (by omega) (by decide)
    ((by decide : factor < (11:ℕ)^4).trans_le
      (Nat.pow_le_pow_left ((Nat.succ_le_succ hm).trans (initial_order h hd)) 4))

theorem graph {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (hm : 10 ≤ G.edgeSet.ncard) (fit : Host.fork.Fits G B) (build : Grows G B univ) :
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
end Bounds811.Five.Fork10
