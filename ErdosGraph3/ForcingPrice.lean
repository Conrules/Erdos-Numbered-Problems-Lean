import ErdosGraph3.ForcingMoment
import ErdosGraph3.ForcingQuarter

/-!
# A finite upper bound for both versions of Erdős 766

For every choice of s,t with (s+1)+(t+1)=k and
l ≤ (s+1)(t+1), the minimum over fixed l-edge patterns
obeys the displayed star inequality. The same inequality
holds for the variable threshold minus one. If the right
side is too small to allow a balanced host cut, then
every minimizer is bipartite.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

open scoped ENat
open Bounds567.Packing

def Toll (n s t e : ℕ) : Prop :=
  (2*e - n*s)^(s+1) ≤ n^s * (n.descFactorial (s+1)*t)

def Cheap (n s t : ℕ) : Prop := ¬ Toll n s t (n^2/4)

lemma Toll.mono (h : Toll n s t b) (u : a ≤ b) : Toll n s t a :=
  le_trans (Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 u) _) _) h

lemma Cheap.lt (h : Cheap n s t) (p : Toll n s t a) : a < n^2/4 :=
  lt_of_not_ge fun v => h (p.mono v)

theorem cut_price (n : ℕ) (u : #A ≤ s+1) (v : #(Aᶜ) ≤ t+1)
    (h : 0 < (across A).edgeSet.ncard) :
    Toll n s t (extremalNumber n (across A)) := by
  obtain ⟨G,f,e⟩ := maximal_free n h
  rw [← e]
  exact no_pair_bound fun c => f ((across_completePair u v).trans c)

theorem pattern_price (n : ℕ) (size : (s+1)+(t+1)=k) (h : l ≤ (s+1)*(t+1)) :
    ∃ e : ℕ, (e : ℕ∞) = minExtremalNumber n k l ∧ Toll n s t e := by
  obtain ⟨A,_,u⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := s+1)
    (by simp only [card_univ,Fintype.card_fin]; omega)
  have v : #(Aᶜ) = t+1 := by have := across_total A; omega
  have w : l ≤ (across A).edgeSet.ncard := by rw [across_size,u,v]; exact h
  have p : 0 < (across A).edgeSet.ncard := by rw [across_size,u,v]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨H,_,eq⟩ := minimum n (w.trans (cap _))
  refine ⟨_,eq,(cut_price n u.le v.le p).mono ?_⟩
  exact_mod_cast (eq.le.trans (fixed_bound n w))

theorem forcing_price (n : ℕ) (size : (s+1)+(t+1)=k)
    (h : l ≤ (s+1)*(t+1)) : Toll n s t (forcingNumber n k l - 1) := by
  obtain ⟨e,eq,v⟩ := pattern_price n size h
  exact v.mono (by exact_mod_cast (variable_le_fixed n k l).trans eq.ge)

theorem minimizer_shape (size : (s+1)+(t+1)=k) (v : l ≤ (s+1)*(t+1))
    (test : Cheap n s t) (opt : (extremalNumber n H : ℕ∞) ≤ minExtremalNumber n k l) :
    extremalNumber n H < n^2/4 ∧ ∃ A, H ≤ across A := by
  obtain ⟨e,eq,h⟩ := pattern_price n size v
  have r : extremalNumber n H ≤ e := by exact_mod_cast opt.trans eq.ge
  have u := r.trans_lt (test.lt h)
  exact ⟨u,contained_in_cut u⟩

#print axioms pattern_price
#print axioms forcing_price
#print axioms minimizer_shape
end Bounds766
