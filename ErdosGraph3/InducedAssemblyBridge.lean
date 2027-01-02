import ErdosGraph3.InducedAssemblySupport

/-!
# From an exterior to an extremal construction

Attach a clique of order k+1 to an exterior at one vertex via a bridge.
A size gap in the supported subsets suffices, with no connectivity requirement.
-/

noncomputable section
namespace Bounds614.Assembly
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

theorem bridge (h : Exterior G S z k) (a : U) (p : #P = k+1) :
    Avoids (link ⊤ G {a} z) (P.disjSum S) k := by
  intro T u v f
  obtain ⟨i,j⟩ := subset_disjSum.mp u
  rw [←toLeft_disjSum_toRight (u:=T)] at f
  have q := card_toLeft_add_card_toRight (u:=T)
  have w := card_le_card i
  obtain ⟨b,c⟩ := h j (card_pos.mp (by omega)) (supported_right f)
  have y := three_left f (card_pos.mp (by omega))
  omega

/-- A single bridge to a suitable exterior suffices. The unused vertices
become leaves after the bridge is installed. -/
theorem attach (h : Exterior G S z k) (j : z ∈ S) (l : k+1+#S ≤ n)
    (e : #(edges G S)+1 = #S+r) : Witness k n (target n k + r) := by
  let P := (univ : Finset (Fin (k+1)))
  let a : Fin (k+1) := 0
  have q : #P = k+1 := by simp [P]
  have w : Witness k (k+1+#S) ((k+1).choose 2 + #S+r) := by
    refine ⟨_,_,_,bridge h a q,by rw [card_disjSum,q],?_⟩
    rw [edge_count _ _ (singleton_subset_iff.mpr (show a ∈ P from mem_univ _)) j,
      full_edges,q,card_singleton]
    omega
  have b := extend w (by omega) (n-(k+1+#S))
  rw [Nat.add_sub_of_le l] at b
  rw [show target n k + r = (k+1).choose 2 + #S+r+(n-(k+1+#S)) by unfold target; omega]
  exact b

theorem small_exact (p : 3000 ≤ k) (l : k+1 ≤ n) (h : n ≤ 2*k) :
    IsLeast (Orders n k) (n.choose 2 - target n k) := by
  apply minimal (base l)
  intro G a
  simpa using Cycles.first a p (by simpa)

#print axioms bridge
#print axioms attach
#print axioms small_exact
end Bounds614.Assembly
