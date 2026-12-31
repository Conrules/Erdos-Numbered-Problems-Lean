import ErdosGraph3.EvenBridgeClones

/-!
# Colour costs for a split

The cost unit is n^(2/3). The fixed slack factor 1.00001
allows rounding up to a prime as well as the lower order
colours in a base construction.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

def mass (n : ℕ) := (n:ℝ)^(power 2)
def slack : ℝ := 100001/100000
def Fits (n : ℕ) (x : ℝ) := ∃ k : ℕ, Admits 3 (n+1) k ∧ (k:ℝ) ≤ x
def BaseCase (B : ℕ) := ∃ k : ℕ, Admits 3 B k ∧ (k:ℝ) ≤ slack*mass B
def Ready (N : ℕ) :=
  ∀ a : ℕ, N ≤ a → ∃ p : ℕ, IsPrimePow p ∧ a < p^3 ∧ (p:ℝ)^2 ≤ slack*mass a

lemma ready : ∃ N, Ready N := by
  obtain ⟨N,h⟩ := eventually_atTop.1
    (prime 2 (by norm_num : (1:ℝ) < 1000001/1000000))
  refine ⟨N,fun a e => ?_⟩
  obtain ⟨p,b,l,t⟩ := h a e
  exact ⟨p,(isPrimePow_nat_iff p).mpr ⟨p,1,b,by decide,pow_one p⟩,l,
    t.trans (mul_le_mul_of_nonneg_right (by norm_num [slack]) (by positivity))⟩

lemma BaseCase.fit (h : BaseCase B) (l : n < B) : Fits n (slack*mass B) := by
  obtain ⟨k,v,y⟩ := h
  exact ⟨k,v.mono l le_rfl,y⟩

lemma Fits.weaken (h : Fits n x) (l : x ≤ y) : Fits n y := by
  obtain ⟨k,v,e⟩ := h
  exact ⟨k,v,e.trans l⟩

lemma Ready.split (h : Ready N) (t : N ≤ a) (u : a ≤ b) (r : b ≤ 2*a+1)
    (w : n ≤ a+b+1) (e : Fits b x) : Fits n (slack*mass a + x) := by
  obtain ⟨p,i,l,c⟩ := h a t
  obtain ⟨k,g,v⟩ := e
  refine ⟨p^2+k,(step i l u r g).mono (by omega) le_rfl,?_⟩
  rw [Nat.cast_add,Nat.cast_pow]
  exact add_le_add c v
#print axioms ready
#print axioms BaseCase.fit
#print axioms Fits.weaken
#print axioms Ready.split
end Bounds555.Bridge
