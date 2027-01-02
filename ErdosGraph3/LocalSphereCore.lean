import ErdosGraph3.LocalSphereCap

/-!
# Taking a subgraph of maximal minimum degree

The degeneracy controls the order of a graph with bounded
independence number. It also controls the edge count, which
will allow a logarithmic refinement.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

def Degenerate (G : SimpleGraph V) (S : Finset V) (d : ℕ) :=
  ∀ ⦃A : Finset V⦄, A ⊆ S → A.Nonempty → ∃ x ∈ A, deg G A x ≤ d

theorem core (G : SimpleGraph V) (w : S.Nonempty) :
    ∃ d, Degenerate G S d ∧ ∃ A ⊆ S, A.Nonempty ∧ Floor G A d := by
  let F := (range (#S+1)).filter (fun i => ∃ A ⊆ S, A.Nonempty ∧ Floor G A i)
  have b : F.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
    S,Subset.rfl,w,fun _ _ => Nat.zero_le _⟩⟩
  refine ⟨F.max' b,?_,(mem_filter.mp (F.max'_mem b)).2⟩
  intro A u a
  by_contra! q
  obtain ⟨x,t⟩ := a
  have r := q x t
  have v : deg G A x ≤ #S := (card_filter_le ..).trans (card_le_card u)
  have l : F.max' b + 1 ∈ F :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),A,u,⟨x,t⟩,q⟩
  exact (Nat.not_succ_le_self _) (F.le_max' _ l)

lemma Degenerate.sub (u : Degenerate G S d) (a : A ⊆ S) : Degenerate G A d :=
  fun _ r => u (r.trans a)

theorem Degenerate.order (u : Degenerate G S d) (g : Limited Gᶜ S K) :
    #S ≤ K*(d+1) := by
  induction K generalizing S with
  | zero => simp [g.empty]
  | succ K ih =>
    rcases S.eq_empty_or_nonempty with l|l
    · simp [l]
    obtain ⟨x,i,c⟩ := u Subset.rfl l
    have a : near Gᶜ S x ⊆ S := fun _ j => (mem_near.mp j).1
    have t : deg Gᶜ S x ≤ K*(d+1) :=
      ih (u.sub a) (g.drop a i fun _ j => (mem_near.mp j).2)
    have b := deg_add G i
    rw [Nat.succ_mul]
    omega

theorem Degenerate.edges_le {S : Finset V} (u : Degenerate G S d) :
    #(edges G S) ≤ #S * d := by
  rcases S.eq_empty_or_nonempty with l|l
  · have h := handshake G S
    rw [l,sum_empty] at h
    rw [l]
    omega
  obtain ⟨x,i,c⟩ := u Subset.rfl l
  have t := Degenerate.edges_le (u.sub (erase_subset x S))
  have a := remove G i
  have b := congrArg (fun z => z*d) (card_erase_add_one i)
  simp only [add_mul,one_mul] at b
  omega
termination_by #S
decreasing_by exact card_erase_lt_of_mem i

#print axioms core
#print axioms Degenerate.order
#print axioms Degenerate.edges_le
end Bounds667.Sphere
