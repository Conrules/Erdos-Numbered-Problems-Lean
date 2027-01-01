import ErdosGraph3.BookDegreeMoment

/-!
# A finite threshold at t m² − m + 1 vertices

At this order the common-neighbour bound t gives mean
degree at most t m exactly. The resulting threshold uses
only rational arithmetic.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

def size (t m : ℕ) := t*m^2-m+1
def threshold (t m : ℕ) := size t m * f (t+1) (t*m)

lemma size_identity (p : 1 ≤ t) (q : 1 ≤ m) :
    size t m + m = t*m^2+1 := by
  have h : m ≤ t*m^2 := by
    simpa only [one_mul] using Nat.mul_le_mul p (show m ≤ m^2 from by nlinarith)
  unfold size
  omega

lemma degree_identity (p : 1 ≤ t) (q : 1 ≤ m) :
    (size t m - 1)*t + t*m = (t*m)^2 := by
  have a := size_identity p q
  have b : size t m - 1 + m = t*m^2 := by
    have h : 1 ≤ size t m := Nat.succ_pos _
    omega
  rw [mul_comm _ t,← mul_add,b]
  ring

lemma Pair.threshold_bound {G : SimpleGraph (Fin (Bounds159.Weight.size t m))}
    [DecidableRel G.Adj] (h : Pair G t) (g : Limited Gᶜ univ k)
    (p : 1 ≤ t) (q : 1 ≤ m) : threshold t m ≤ k := by
  have a := h.size g (Nat.mul_pos p q) (by
    rw [Fintype.card_fin,degree_identity p q])
  rw [Fintype.card_fin] at a
  exact a
#print axioms degree_identity
#print axioms Pair.threshold_bound
end Bounds159.Weight
