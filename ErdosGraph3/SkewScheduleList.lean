import ErdosGraph3.SkewChoicePick

/-!
# Schedules of sparse groups

Each entry bounds how many neighbours a later vertex may have
in the corresponding group. Charge every possible internal edge.
-/

noncomputable section
namespace Bounds563.Plan
open Finset SimpleGraph Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℕ}

def valid (t : ℕ) (L : List ℕ) := ∀ w ∈ L, w ≤ t

def need (t : ℕ) : List ℕ → ℝ
  | [] => 1
  | w::L => price t w * need t L

def order (t : ℕ) (L : List ℕ) := L.length*t

def error (t : ℕ) : List ℕ → ℝ
  | [] => 0
  | w::L => (t:ℝ)*(t-1) + 2*w*order t L + error t L

def success (G : SimpleGraph V) (S : Finset V) (t : ℕ) (L : List ℕ) :=
  ∃ X ⊆ S, #X = order t L ∧ mass G X ≤ error t L

lemma valid_cons : valid t (w::L) ↔ w ≤ t ∧ valid t L := by simp [valid]

lemma need_one (h : valid t L) : 1 ≤ need t L := by
  induction L with
  | nil => exact le_rfl
  | cons w L ih =>
    obtain ⟨a,b⟩ := valid_cons.mp h
    exact one_le_mul_of_one_le_of_one_le (price_one a) (ih b)

lemma need_both (p : valid t L) (q : valid t R) :
    4*(t:ℝ)^2 ≤ 4*(t:ℝ)^2 * need t L * need t R :=
  (le_mul_of_one_le_right (by positivity : 0 ≤ 4*(t:ℝ)^2) (need_one p)).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans (need_one p))) (need_one q))

lemma success.restrict (h : success G T t L) (s : T ⊆ S) : success G S t L := by
  obtain ⟨X,i,q⟩ := h
  exact ⟨X,i.trans s,q⟩

lemma empty (G : SimpleGraph V) (S : Finset V) (t : ℕ) : success G S t [] :=
  ⟨∅,empty_subset _,by simp [order],by simp [mass,arcs,error]⟩
#print axioms valid_cons
#print axioms need_one
#print axioms need_both
#print axioms empty
end Bounds563.Plan
