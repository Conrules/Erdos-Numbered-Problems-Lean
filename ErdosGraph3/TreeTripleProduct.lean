import ErdosGraph3.TreeTripleEnvelope
import Mathlib.Tactic.Ring

/-!
# A product obstruction for binary-tree colourings of triples

For a full binary tree of positive height h, the largest red and
blue subsets have product at least 2(h+1). The functions used at
a fork may distinguish individual descendant nodes.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {p q s t i l : ℕ}

theorem product_envelope : Envelope (fun a b => (a:ℝ)*b/2) := by
  constructor
  · intro a b p q t
    have u : 2 ≤ a*b := by
      rcases lt_or_ge a 2 with h|h
      · rw [show a = 1 by omega,one_mul]
        omega
      exact h.trans (Nat.le_mul_of_pos_right _ q)
    linarith only [show (2:ℝ) ≤ a*b by exact_mod_cast u]
  intro a b i j _ u _ v
  rw [Nat.cast_sub u.le,Nat.cast_sub v.le]
  rcases le_total ((i:ℝ)*b/2+a*j/2) ((a-i:ℝ)*b/2+a*(b-j)/2) with h|h
  · exact min_le_of_left_le (by linarith only [h])
  exact min_le_of_right_le (by linarith only [h])

theorem Fits.product (g : Fits e c h a b) (q : 3 ≤ a+b) :
    2*(h+1) ≤ a*b := by
  have w := g.bound q product_envelope
  have t : (2:ℝ)*(h+1) ≤ a*b := by linarith only [w]
  exact_mod_cast t

theorem Tree.product (g : Tree e c h S) (p : 0 < h) :
    2*(h+1) ≤ cap c false S * cap c true S := by
  have w : Fits e c h (cap c false S) (cap c true S) := ⟨S,g,le_rfl,le_rfl⟩
  apply w.product
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨i,j,u,v,s,t,_⟩ := w.split
  omega

theorem Tree.witness (g : Tree e c h S) (p : 0 < h) (l : (k-1)^2 < 2*(h+1)) :
    ∃ X ⊆ S, #X = k ∧ ∃ z, MonoOn 3 c X z := by
  have v : ∃ z, k ≤ cap c z S := by
    by_contra! b
    have u : cap c false S ≤ k-1 := Nat.le_sub_one_of_lt (b false)
    have t : cap c true S ≤ k-1 := Nat.le_sub_one_of_lt (b true)
    rw [sq] at l
    exact l.not_ge ((g.product p).trans (Nat.mul_le_mul u t))
  obtain ⟨z,i⟩ := v
  obtain ⟨U,u,v,w⟩ := attained c z S
  obtain ⟨X,x,y⟩ := exists_subset_card_eq (i.trans_eq v.symm)
  exact ⟨X,x.trans u,y,z,fun E a => w E (a.trans x)⟩

#print axioms product_envelope
#print axioms Tree.product
#print axioms Tree.witness
end Bounds564
