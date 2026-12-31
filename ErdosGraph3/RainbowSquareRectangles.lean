import ErdosGraph3.RainbowSquareTransfer
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A recursion for all Latin rectangles simultaneously

The estimates are uniform over row and column labels.
The number of colours is the scale parameter. The input
estimate requires side sum at most n and the output
estimate only requires each side at most n.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {i j : Fin n}
  {g : ℝ → ℝ} {ε δ z : ℝ}

open Filter

def Rectangles (g : ℝ → ℝ) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ {X Y : Type} {R : X → Y → Prop} {c : X → Y → Fin n},
    Latin R c → ∀ (A : Finset X) (B : Finset Y), #A + #B ≤ n →
      (1 + g (((#A:ℝ) + #B) / n)) * weight R A B ≤ (#A:ℝ)*#B + ε*n^2

def Valid (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Rectangles g ε n

def RegularValue (g : ℝ → ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ g x ∧ g x ≤ 1

lemma Rectangles.flank_bound (h : Rectangles g ε n) (t : Latin R c)
    (A : Finset X) (hb : #B ≤ n) (i : Fin n) :
    (1 + g ((#B:ℝ)/n)) * flank R c A B i ≤
      size R c A B i * ((#B:ℝ) - size R c A B i) + ε*n^2 := by
  obtain ⟨p,q⟩ := t.dims A B i
  have d : #(B \ cols R c A B i) + #(cols R c A B i) = #B :=
    card_sdiff_add_card_eq_card cols_sub
  have e : (#(B \ cols R c A B i) : ℝ) + size R c A B i = #B := by
    rw [← q]
    exact_mod_cast d
  have f : #(rows R c A B i) + #(B \ cols R c A B i) = #B := by
    have u : #(rows R c A B i) = #(cols R c A B i) := by exact_mod_cast p.trans q.symm
    omega
  have k := h t _ _ (f.le.trans hb)
  rw [← Nat.cast_add,f,p,eq_sub_of_add_eq e] at k
  exact k

lemma Rectangles.improve (h : Rectangles g (δ^2/4) n) (r : RegularValue g)
    (p : 0 < (n:ℝ)) (d : 0 < δ) (large : 2 ≤ δ*n) (t : Latin R c)
    (ha : #A ≤ n) (hb : #B ≤ n) :
    (1 + advance ((#A:ℝ)/n) (g ((#B:ℝ)/n))) * weight R A B ≤
      (#A:ℝ)*#B + δ*n^2 := by
  have za := r ((#B:ℝ)/n) (by positivity) ((div_le_one p).mpr (by exact_mod_cast hb))
  have qa : (#A:ℝ) ≤ n := by exact_mod_cast ha
  have u := advance_range (show 0 ≤ (#A:ℝ)/n by positivity) ((div_le_one p).mpr qa)
    za.1 za.2
  have v := size_second R c A B
  rw [Fintype.card_fin] at v
  have f := t.combined (h.flank_bound t A hb) za.1
  exact absorb p (by positivity) (by positivity) (weight_nn ..) d large u.2
    (transfer p (by positivity) qa (weight_nn ..) (by positivity) za.2 v f)

#print axioms Rectangles.flank_bound
#print axioms Rectangles.improve
end Bounds810
