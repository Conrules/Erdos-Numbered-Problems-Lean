import ErdosGraph3.ShortCriticalTwo

/-!
# Five edges can be missing at order k+3

Here k is the number of colours that do not suffice.
The clique and edge information are retained together
so that the estimates apply to Ramsey numbers as well.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545.Sparse

lemma nonedge (h : Critical G S k) (w : #S = k+3) (p : 1 ≤ k)
    (i : x ∈ S) (j : y ∈ S) (a : x ≠ y) (q : ¬G.Adj x y) :
    (∃ U ⊆ S, G.IsNClique k U) ∧ (k+1).choose 2+2*k ≤ edges G S+2 := by
  let T := (S.erase x).erase y
  have e : T = S \ {x,y} := by ext; simp [T];tauto
  have m : Gᶜ.IsClique (↑({x,y} : Finset V) : Set V) := by
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun z => ⟨z,q⟩
  have b : ¬ Paint G T (k-1) := by
    rw [e]
    intro f
    have z := fresh f m
    rw [Nat.sub_add_cancel p] at z
    exact h.1 z
  have t : #T = k+1 := by
    have := card_erase_add_one i
    have := card_erase_add_one (mem_erase.mpr ⟨a.symm,j⟩)
    unfold T
    omega
  obtain ⟨U,l,u⟩ := short b (by omega)
  rw [Nat.sub_add_cancel p] at u
  have z := extra h i j a t l u
  have g := after_pair h i j a q
  have v : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨⟨U,l.trans v,u⟩,?_⟩
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  change k + k.choose 2 + 2*k ≤ edges G S + 2
  omega

theorem five (h : Critical G S k) (w : #S = k+3) (p : 1 ≤ k) :
    (∃ U ⊆ S, G.IsNClique (k+1) U) ∨
    ((∃ U ⊆ S, G.IsNClique k U) ∧ (k+1).choose 2+2*k ≤ edges G S+2) := by
  by_cases e : G.IsClique (S : Set V)
  · obtain ⟨T,i,a⟩ := exists_subset_card_eq (show k+1 ≤ #S by omega)
    exact Or.inl ⟨T,i,fun _ j _ l => e (i j) (i l),a⟩
  obtain ⟨x,y,q,z⟩ := G.not_isClique_iff.mp e
  exact Or.inr (nonedge h w p x.property y.property (fun t => q (Subtype.ext t)) z)

#print axioms nonedge
#print axioms five
end Bounds87.Short
