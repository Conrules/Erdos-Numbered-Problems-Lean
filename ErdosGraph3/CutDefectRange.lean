import ErdosGraph3.CutDefectShape

/-!
# Shore sizes near the maximum bipartite edge count

On k=2a+r vertices, with r zero or one, a minimizer
at a(a+r)−m edges has a shore of size a−d for some
d with d(d+r) ≤ m. In particular, the penultimate
value has only one candidate for odd k and at most two
for even k. The bound on n is explicit.
-/

noncomputable section
namespace Bounds766.Cut
open Finset SimpleGraph
open scoped ENat
open scoped Classical

variable {k l n a b : ℕ} {H K : SimpleGraph (Fin k)} {A B : Finset (Fin k)}

variable {r m : ℕ}

lemma orient (p : H ≤ across A) : ∃ b, b ≤ k/2 ∧ Shape H b := by
  rcases le_total #A #Aᶜ with u|u
  · exact ⟨#A,by have := across_total A; omega,A,rfl,p⟩
  exact ⟨#Aᶜ,by have := across_total A; omega,Aᶜ,rfl,complement p⟩

lemma account (size : k = 2*a+r) (d : ℕ) (fit : b+d = a) :
    b*(k-b)+d*(d+r) = a*(a+r) := by
  rw [show k-b = b+2*d+r by omega,← fit]
  ring

lemma range (size : k = 2*a+r) (parity : r ≤ 1)
    (cost : H.edgeSet.ncard+m = a*(a+r)) (cut : ∃ A, H ≤ across A) :
    ∃ d, d ≤ a ∧ d*(d+r) ≤ m ∧ Shape H (a-d) := by
  obtain ⟨A,u⟩ := cut
  obtain ⟨b,h,v⟩ := orient u
  have l := account (b := b) size (a-b) (by omega)
  have := v.capacity
  exact ⟨a-b,by omega,by omega,by rwa [show a-(a-b) = b by omega]⟩

lemma optimal_cut (hk : 2 ≤ k) (hn : sufficientOrder k ≤ n)
    (u : l ≤ k^2/4) (p : (extremalNumber n H : ℕ∞) ≤ minExtremalNumber n k l) :
    ∃ A, H ≤ across A := by
  obtain ⟨sz,e⟩ := balanced_parameters hk
  exact (minimizer_shape sz (u.trans_eq e) (cheap_balanced hk hn) p).2

lemma top_size (size : k = 2*a+r) (parity : r ≤ 1) :
    k^2/4 = a*(a+r) := by
  rw [← half_product,show k/2 = a by omega,show k-a = a+r by omega]

theorem optimum_range (size : k = 2*a+r) (parity : r ≤ 1) (hk : 2 ≤ k)
    (hn : sufficientOrder k ≤ n) (cost : H.edgeSet.ncard+m = a*(a+r))
    (p : (extremalNumber n H : ℕ∞) ≤ minExtremalNumber n k H.edgeSet.ncard) :
    ∃ d, d ≤ a ∧ d*(d+r) ≤ m ∧ Shape H (a-d) := by
  have q := top_size size parity
  exact range size parity cost (optimal_cut hk hn (by omega) p)

theorem odd_cut (size : k = 2*a+1) (cost : H.edgeSet.ncard+1 = a*(a+1))
    (cut : ∃ A, H ≤ across A) : Shape H a := by
  obtain ⟨d,_,e,v⟩ := range size le_rfl cost cut
  have : d = 0 := by nlinarith
  rwa [this,Nat.sub_zero] at v

theorem even_cut (size : k = 2*a) (cost : H.edgeSet.ncard+1 = a*a)
    (cut : ∃ A, H ≤ across A) : Shape H a ∨ Shape H (a-1) := by
  obtain ⟨d,_,e,v⟩ := range (r := 0) size (by decide) cost cut
  rcases (show d = 0 ∨ d = 1 by
    have : d ≤ 1 := by nlinarith
    omega) with rfl|rfl
  · exact .inl v
  exact .inr v

#print axioms range
#print axioms optimum_range
#print axioms odd_cut
#print axioms even_cut
end Bounds766.Cut
