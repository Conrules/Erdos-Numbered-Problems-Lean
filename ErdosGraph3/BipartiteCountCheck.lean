import ErdosGraph3.BipartiteCountStars

/-!
# Checking all bipartition sizes arithmetically

The test only uses integers. At a putative edge count l we use
the tangent at the floor of l divided by the size of the part
containing the centres. We also test the transpose.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c x y z : V}
  {k l n m s d r t : ℕ} {A B S : Finset V}

def excessive (s d a b l : ℕ) : Prop :=
  let m := l/b
  a.choose (s+1)*d+b*(m*m.choose s) < b*m.choose (s+1) + l*m.choose s

def rulesOut (s d a b l : ℕ) : Prop :=
  a*b < l ∨ excessive s d a b l ∨ excessive s d b a l

def Check (s d k l : ℕ) :=
  ∀ i : Fin (k/2+1), rulesOut s d i (k-i.val) l

instance (s d a b l : ℕ) : Decidable (excessive s d a b l) := by unfold excessive; infer_instance
instance (s d a b l : ℕ) : Decidable (rulesOut s d a b l) := by unfold rulesOut; infer_instance
instance (s d k l : ℕ) : Decidable (Check s d k l) := by unfold Check; infer_instance

lemma Cap.possible (p : Cap G (s+1) d) (w : G.IsBipartiteWith A B)
    (h : l ≤ G.edgeSet.ncard) : ¬excessive s d #A #B l := by
  have u := p.tangent_bound w (l/#B)
  exact not_lt_of_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans u)

lemma Cap.obstruction (p : Cap G (s+1) d) (w : G.IsBipartiteWith A B)
    (u : #A ≤ #B) (e : #A+#B=k) (q : Check s d k l) : G.edgeSet.ncard < l := by
  by_contra! h
  have j : rulesOut s d #A #B l := by
    have f := q ⟨#A,by omega⟩
    change rulesOut s d #A (k-#A) l at f
    rwa [show k-#A = #B by omega] at f
  rcases j with i|i|i
  · exact i.not_ge (h.trans (side_small w))
  · exact p.possible w h i
  exact p.possible w.symm h i

theorem Cap.bound (p : Cap G (s+1) d) (w : G.IsBipartite)
    (q : Check s d (Fintype.card V) l) : G.edgeSet.ncard < l := by
  obtain ⟨A,f⟩ := bipartition w
  rcases le_total #A #Aᶜ with u|u
  · exact p.obstruction f u (card_add_card_compl A) q
  exact p.obstruction f.symm u ((add_comm ..).trans (card_add_card_compl A)) q

lemma pair_check (q : Check 1 1 k l) {U : SimpleGraph (Fin k)}
    (p : PairCap U 1) (w : U.IsBipartite) : U.edgeSet.ncard < l :=
  (cap_two p).bound w (by simpa using q)

lemma triple_check (q : Check 2 2 k l) {U : SimpleGraph (Fin k)}
    (p : No33 U) (w : U.IsBipartite) : U.edgeSet.ncard < l :=
  (cap_three p).bound w (by simpa using q)

#print axioms Cap.bound
#print axioms pair_check
#print axioms triple_check
end Bounds766.Count
