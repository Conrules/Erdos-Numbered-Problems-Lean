import ErdosGraph3.FiveHostGraph
import ErdosGraph3.FiveAlmost14Entries
import ErdosGraph3.FiveAlmost14Patterns
import ErdosGraph3.FiveCore

/-!
# Erdős 811, K5 minus one edge

The bound counts ordered tuples of five distinct vertices admitting
a rainbow copy in some order. It applies to any completely balanced
colouring using at least 14 colours. The graph statement additionally
allows taking subgraphs and adjoining leaves or isolated vertices,
with the palette size equal to the final edge count.
-/

namespace Bounds811.Five.Almost14
open Finset Filter SimpleGraph
open scoped Classical

theorem certified : data.Checked 14 .almost factor :=
  data.checked 14 .almost zero fresh entries patterns

variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

theorem count (hm : 14 ≤ m) (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ 15245 * (Fintype.card V + #(Host.almost.witnesses c)) := by
  simpa only [Host.loss,factor,reduceCtorEq,if_false] using
    Host.count (den := factor) (certified.works hm) (by omega) h

theorem fraction [Nonempty V] (hm : 14 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 5 ≤ 21814 * #(Host.almost.witnesses c) := by
  have small : 15 ≤ Fintype.card V := (Nat.succ_le_succ hm).trans (initial_order h hd)
  have a := Nat.mul_le_mul_right (Fintype.card V) (Nat.pow_le_pow_left small 4)
  rw [← pow_succ,show 4+1 = 5 from rfl] at a
  have b := count hm h
  omega

theorem rainbow [Nonempty V] (hm : 14 ≤ m) (h : Balanced c d) (hd : 0 < d) :
    Host.almost.Contains c :=
  Host.from_rigid h certified hm (by omega) (by decide)
    ((by decide : factor < (15:ℕ)^4).trans_le
      (Nat.pow_le_pow_left ((Nat.succ_le_succ hm).trans (initial_order h hd)) 4))

theorem graph {X : Type*} [Fintype X] {G : SimpleGraph X} {B : Finset X}
    (hm : 14 ≤ G.edgeSet.ncard) (fit : Host.almost.Fits G B) (build : Grows G B univ) :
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
end Bounds811.Five.Almost14
