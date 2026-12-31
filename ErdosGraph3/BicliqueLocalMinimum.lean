import ErdosGraph3.BicliqueLocalSparse

/-!
# The minimum in the size Ramsey problem is attained

Large explicit hosts handle every n after shrinking the target.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

lemma shrink (e : m ≤ n) (h : completePair n n ⊑ G) : completePair m m ⊑ G := by
  obtain ⟨P,Q,p,q,j⟩ := copy_sets h
  exact pair_of_adj (e.trans_eq p.symm) (e.trans_eq q.symm) j

lemma monotone (h : arrows G n n) (e : m ≤ n) : arrows G m m :=
  fun R i => (h R i).imp (shrink e) (shrink e)

theorem achieved (n : ℕ) : ∃ v : ℕ, ∃ G : SimpleGraph (Fin v),
    G.edgeSet.ncard = size n ∧ arrows G n n := by
  have h := witness (show 4096 ≤ n+4096 by omega)
  have f := monotone h (show n ≤ n+4096 by omega)
  let t := 2*Matrix.halfSide (n+4096)
  let u := columns (n+4096)
  have a : (admissible n n).Nonempty :=
    ⟨_,t+u,host t u,rfl,f⟩
  exact Nat.sInf_mem a

theorem discrete (p : 2 ≤ n) :
    target n < exp 1 * (n:ℝ)^2 * (2*(size n:ℝ))^(n-1) := by
  obtain ⟨_,G,e,h⟩ := achieved n
  rw [←e]
  exact general h p
#print axioms monotone
#print axioms achieved
#print axioms discrete
end Bounds560.Local
