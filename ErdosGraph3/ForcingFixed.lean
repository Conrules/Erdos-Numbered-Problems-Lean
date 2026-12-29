import ErdosGraph3.ForcingOrder
import Mathlib.Data.ENat.Lattice

/-!
# Erdős 766. A transfer principle for fixed forbidden graphs

minExtremalNumber uses the quantifiers on
https://www.erdosproblems.com/766 . The graph witnessing the
upper bound has to work in every host. A sufficient condition
for a d-edge gain is that every deletion of at most d edges of
H still contains the same K. We also record the elementary
monotonicity of the minimum in full generality.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

open scoped ENat

def minExtremalNumber (n k l : ℕ) : ℕ∞ :=
  ⨅ (H : SimpleGraph (Fin k)) (_ : H.edgeSet.ncard = l), (extremalNumber n H : ℕ∞)

lemma by_pattern (n : ℕ) (e : H.edgeSet.ncard = l) :
    minExtremalNumber n k l ≤ extremalNumber n H := iInf₂_le H e

lemma all_patterns (h : ∀ H : SimpleGraph (Fin k), H.edgeSet.ncard = l →
    a ≤ extremalNumber n H) : (a : ℕ∞) ≤ minExtremalNumber n k l := by
  apply le_iInf₂
  intro H e
  exact_mod_cast h H e

theorem fixed_monotone (n k : ℕ) : Monotone (minExtremalNumber n k) := by
  intro a b h
  apply le_iInf₂
  intro H v
  obtain ⟨K,sub,u⟩ := choose_edges (h.trans_eq v.symm)
  refine (by_pattern n u).trans ?_
  exact_mod_cast (IsContained.of_le sub).extremalNumber_le (n := n)

lemma free_le (h : H.Free G) : G.edgeSet.ncard ≤ extremalNumber n H := by
  rw [edges]
  simpa using card_edgeFinset_le_extremalNumber h

lemma maximal_free (n : ℕ) (hp : 0 < H.edgeSet.ncard) :
    ∃ G : SimpleGraph (Fin n), H.Free G ∧ G.edgeSet.ncard = extremalNumber n H := by
  rcases Nat.eq_zero_or_pos (extremalNumber n H) with z|pos
  · refine ⟨⊥,fun c => ?_,by simp [z]⟩
    have t := copy_edges c
    simp at t
    omega
  have u : extremalNumber n H - 1 < extremalNumber (Fintype.card (Fin n)) H := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨G,d,g,e⟩ := (lt_extremalNumber_iff H _).mp u
  have p := free_le g
  rw [← edges] at e
  exact ⟨G,g,by omega⟩

def Survives (K H : SimpleGraph (Fin k)) (d : ℕ) : Prop :=
  ∀ J ≤ H, H.edgeSet.ncard ≤ J.edgeSet.ncard + d → K ⊑ J

lemma Survives.lift (h : Survives K H a) (sub : G ≤ G')
    (w : G'.edgeSet.ncard ≤ G.edgeSet.ncard + a) (free : K.Free G) : H.Free G' := by
  intro c
  obtain ⟨J,t,u,b⟩ := trace sub c
  exact free ((h J t (by omega)).trans u)

theorem Survives.price (h : Survives K H a) (kn : k ≤ n) (kp : 0 < K.edgeSet.ncard) :
    extremalNumber n K + a ≤ extremalNumber n H := by
  obtain ⟨G,f,t⟩ := maximal_free n kp
  have room : extremalNumber n K + a ≤ n.choose 2 := by
    by_contra! bad
    have w : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ G.edgeSet.ncard + a := by
      rw [full,t]
      omega
    exact h.lift le_top w f (top_copy kn H)
  obtain ⟨F,g,v⟩ := enlarge (G := G) (by omega) room
  exact v.symm.le.trans (free_le (h.lift g (by omega) f))

theorem Survives.strict (h : Survives K H a) (kn : k ≤ n) (kp : 0 < K.edgeSet.ncard)
    (ap : 0 < a) (opt : (extremalNumber n H : ℕ∞) ≤ minExtremalNumber n k H.edgeSet.ncard) :
    minExtremalNumber n k K.edgeSet.ncard < minExtremalNumber n k H.edgeSet.ncard := by
  refine lt_of_le_of_lt (by_pattern n (H := K) rfl) (lt_of_lt_of_le ?_ opt)
  have := h.price kn kp
  exact_mod_cast (show extremalNumber n K < extremalNumber n H by omega)

#print axioms fixed_monotone
#print axioms Survives.price
#print axioms Survives.strict
end Bounds766
