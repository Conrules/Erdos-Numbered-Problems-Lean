import ErdosGraph3.WengerWeights
import ErdosGraph3.WengerSize

/-!
# Two bounds for small bipartite graphs without short cycles

The second estimate first holds under a minimum degree
assumption. Below that threshold delete a vertex and use
induction, starting at order eight with the first estimate.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y a b u v : V} {p q : V × V} {k n m t l : ℕ}

variable [Fintype V]

theorem Clear.thirteen (s : Clear G) (p : G.IsBipartite) :
    52*G.edgeSet.ncard ≤ (Fintype.card V)^2 + 48*Fintype.card V :=
  s.weighted (t := 13) (m := 12) p fun _ _ h =>
    pay_thirteen (card_pos.mpr ⟨_,mem_ns.mpr h⟩) (card_pos.mpr ⟨_,mem_ns.mpr h.symm⟩)

lemma without_size (G : SimpleGraph V) (x : V) :
    (G.induce {x}ᶜ).edgeSet.ncard = G.edgeSet.ncard - D G x := by
  have h := card_edgeFinset_induce_compl_singleton G x
  rw [card_edgeFinset_deleteIncidenceSet,← degree_eq,← Set.ncard_coe_finset,
    coe_edgeFinset,← Set.ncard_coe_finset,coe_edgeFinset] at h
  exact h

theorem Clear.eight (s : Clear G) (p : G.IsBipartite) (h : 8 ≤ Fintype.card V) :
    32*G.edgeSet.ncard ≤ (Fintype.card V)^2 + 24*Fintype.card V := by
  induction n : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h m ih =>
    rw [n] at h
    rcases h.eq_or_lt with e|l
    · have z := s.thirteen p
      rw [n,← e] at z
      rw [← e]
      omega
    by_cases d : ∀ x, 2 ≤ D G x
    · rw [← n]
      exact s.weighted (t := 8) (m := 6) p fun a b _ => pay_eight (d a) (d b)
    push Not at d
    obtain ⟨x,hx⟩ := d
    have c : G.induce {x}ᶜ ⊑ G := ⟨Copy.induce G _⟩
    have a : Fintype.card (({x} : Set V)ᶜ : Set V) = m-1 := by
      rw [Fintype.card_compl_set,n,Fintype.card_unique]
    have g := ih (m-1) (by omega) (s.of_copy c) (Growth.copy_bipartite p c)
      (by rw [a]; omega) a
    rw [without_size] at g
    have u : m^2 = (m-1)^2+2*(m-1)+1 := by
      conv_lhs => rw [show m = m-1+1 by omega]
      ring
    omega

def Dense (k l : ℕ) : Prop :=
  k^2 + 48*k < 52*l ∨ (8 ≤ k ∧ k^2 + 24*k < 32*l)

instance (k l : ℕ) : Decidable (Dense k l) := by unfold Dense; infer_instance

theorem force_four (d : Dense k l) (hp : m.Prime) (v : 2*m^3 ≤ n) :
    m^4 < forcingNumber n k l := by
  obtain ⟨G,b,t,e⟩ := prime_host hp v
  by_contra! h
  obtain ⟨H,f,w⟩ := force_above (h.trans_eq e.symm) G rfl
  have z := t.of_copy w
  have p := Growth.copy_bipartite b w
  rcases d with q|⟨a,q⟩
  · have u := z.thirteen p
    rw [Fintype.card_fin,f] at u
    exact q.not_ge u
  have u := z.eight p (by simpa using a)
  rw [Fintype.card_fin,f] at u
  exact q.not_ge u

#print axioms Clear.thirteen
#print axioms Clear.eight
#print axioms force_four
end Bounds766.Wenger
