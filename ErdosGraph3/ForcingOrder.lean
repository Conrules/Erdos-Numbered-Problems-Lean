import ErdosGraph3.ForcingTrace
import Mathlib.Order.Lattice.Nat

/-!
# Erdős 766. The variable-pattern threshold

The functions in this development have the quantifiers in
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/766.lean.
In this file the k-vertex pattern may depend on the host,
as in f₁ of Erdős (1964), pp. 29–30, 33.
https://www.renyi.hu/~p_erdos/1964-06.pdf
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

def Forces (n k l m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.edgeSet.ncard = m →
    ∃ H : SimpleGraph (Fin k), H.edgeSet.ncard = l ∧ H ⊑ G

def forcingNumber (n k l : ℕ) : ℕ := sInf {m | Forces n k l m}

lemma forcing_le (h : Forces n k l m) : forcingNumber n k l ≤ m :=
  Nat.sInf_le (s := {t | Forces n k l t}) h

lemma forcing_spec (n k l : ℕ) : Forces n k l (forcingNumber n k l) := by
  have h : Set.Nonempty {t | Forces n k l t} := by
    refine ⟨n.choose 2 + 1, fun G w => ?_⟩
    have := cap G
    omega
  exact Nat.sInf_mem h

lemma force_above (h : forcingNumber n k l ≤ m) : Forces n k l m := by
  intro G w
  obtain ⟨F,sub,e⟩ := choose_edges (h.trans_eq w.symm)
  obtain ⟨H,t,c⟩ := forcing_spec _ _ _ F e
  exact ⟨H,t,c.mono_right sub⟩

lemma copy_edges (h : H ⊑ G) : H.edgeSet.ncard ≤ G.edgeSet.ncard := by
  obtain ⟨f⟩ := h
  rw [edges, edges, ← card_edgeSet, ← card_edgeSet]
  exact Fintype.card_le_of_embedding f.mapEdgeSet

lemma top_copy (kn : k ≤ n) (H : SimpleGraph (Fin k)) : H ⊑ (⊤ : SimpleGraph (Fin n)) :=
  isContained_top_iff.mpr ⟨Fin.castLEEmb kn⟩

lemma full_uniq (h : G.edgeSet.ncard = n.choose 2) : G = ⊤ := by
  have p := h.trans (full n).symm
  rw [edges,edges] at p
  exact edgeFinset_inj.mp (eq_of_subset_of_card_le (edgeFinset_mono le_top) p.ge)

lemma feasible (kn : k ≤ n) (h : l ≤ k.choose 2) :
    forcingNumber n k l ≤ n.choose 2 := by
  refine forcing_le fun G e => ?_
  obtain ⟨H,_,u⟩ := choose_edges (h.trans_eq (full k).symm)
  rw [full_uniq e]
  exact ⟨H,u,top_copy kn H⟩

lemma floor_bound (h : l ≤ n.choose 2 + 1) : l ≤ forcingNumber n k l := by
  by_contra! bad
  obtain ⟨G,_,w⟩ := choose_edges (H := (⊤ : SimpleGraph (Fin n)))
    (l := forcingNumber n k l) (by rw [full]; omega)
  obtain ⟨H,q,r⟩ := forcing_spec _ _ _ G w
  exact (Nat.not_le_of_lt bad) (q.symm.le.trans ((copy_edges r).trans_eq w))

/-- The increase in the threshold is at least the increase in
the number of required edges, with no asymptotic qualifier. -/
theorem gap (kn : k ≤ n) (ab : a ≤ b) (h : b ≤ k.choose 2) :
    forcingNumber n k a + b ≤ forcingNumber n k b + a := by
  have hi := feasible kn h
  have lo := floor_bound (n := n) (k := k)
    (h.trans ((Nat.choose_le_choose 2 kn).trans (Nat.le_succ _)))
  suffices forcingNumber n k a ≤ forcingNumber n k b + a - b by omega
  refine forcing_le fun G w => ?_
  obtain ⟨F,s,t⟩ := enlarge (G := G) (by omega) hi
  obtain ⟨H,v,f⟩ := forcing_spec _ _ _ F t
  obtain ⟨K,_,u,q⟩ := trace s f
  obtain ⟨J,r,j⟩ := choose_edges (H := K) (l := a) (by omega)
  exact ⟨J,j,IsContained.mono_left r u⟩

#print axioms forcing_spec
#print axioms feasible
#print axioms floor_bound
#print axioms gap
end Bounds766
