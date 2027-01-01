import ErdosGraph3.LocalMooreWitness
import ErdosGraph3.LocalMooreFifteen

/-!
# Adding a vertex to a graph of girth at least five

Joining a new point to vertices pairwise at distance at least
three creates neither triangles nor four-cycles.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def add (G : SimpleGraph V) (T : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | some u, none => u ∈ T
    | none, some v => v ∈ T
    | some u, some v => G.Adj u v
  symm := by
    constructor
    rintro (_|u) (_|v) h
    · exact h
    · exact h
    · exact h
    exact G.adj_symm h
  loopless := by
    constructor
    rintro (_|u) h
    · exact h
    exact G.irrefl h

def Apart (G : SimpleGraph V) (T : Finset V) :=
  ∀ ⦃x y⦄, x ∈ T → y ∈ T → x ≠ y →
    ¬ G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z → False

lemma Apart.indep (h : Apart G T) (i : x ∈ T) (j : y ∈ T) (e : G.Adj x y) : False :=
  (h i j e.ne).1 e

lemma Apart.unique (h : Apart G T) (i : x ∈ T) (j : y ∈ T)
    (u : G.Adj x z) (v : G.Adj y z) : x = y :=
  by_contra fun e => (h i j e).2 _ u v

theorem triangle_add (t : Square.NoTri G) (h : Apart G T) :
    Square.NoTri (add G T) := by
  rintro (_|x) (_|y) (_|z) a b c
  all_goals try exact a
  all_goals try exact b
  all_goals try exact c
  · exact h.indep a c b
  · exact h.indep a b c
  · exact h.indep c b a
  exact t a b c

theorem square_add (t : Thin G) (h : Apart G T) :
    Thin (add G T) := by
  rintro (_|x) (_|y) (_|z) (_|w) e i j k l
  all_goals try exact rfl
  all_goals try exact (e rfl).elim
  all_goals try exact (show False from i).elim
  all_goals try exact (show False from j).elim
  all_goals try exact (show False from k).elim
  all_goals try exact (show False from l).elim
  · exact congrArg some (h.unique i k (G.adj_symm j) (G.adj_symm l))
  · exact congrArg some (h.unique j l (G.adj_symm i) (G.adj_symm k))
  · exact (e (congrArg some (h.unique i j k l))).elim
  · exact (e (congrArg some (h.unique k l i j))).elim
  exact congrArg some (t (fun v => e (congrArg some v)) i j k l)
#print axioms triangle_add
#print axioms square_add
end Bounds667.Moore
