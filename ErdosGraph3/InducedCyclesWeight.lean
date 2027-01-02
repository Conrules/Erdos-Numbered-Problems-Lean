import ErdosGraph3.InducedCyclesTight

/-!
# Half weight at a distinguished root

Work in doubled units. Each ordinary edge has weight two
and each edge at the root has weight one. This leaves an
exact count of exterior vertices on every circuit.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

def cost (z : V) (e : Finset V) : ℕ := if z ∈ e then 1 else 2

def weight (z : V) (F : Finset (Finset V)) := ∑ e ∈ F, cost z e

def Long (z : V) (E : Finset (Finset V)) (k : ℕ) :=
  ∀ ⦃F⦄, F ⊆ E → F.Nonempty → Euler F → 2*k ≤ weight z F

lemma Long.sub (h : Long z E k) (i : F ⊆ E) : Long z F k :=
  fun _ j => h (j.trans i)

lemma weight_le (z : V) (i : F ⊆ E) : weight z F ≤ weight z E :=
  sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => Nat.zero_le _)

lemma count_weight (z : V) (F : Finset (Finset V)) :
    weight z F + inc F z = 2*#F := by
  have a (e : Finset V) : cost z e + (if z ∈ e then 1 else 0) = 2 := by
    unfold cost
    split <;> rfl
  rw [weight,inc,card_filter,←sum_add_distrib,sum_congr rfl (fun e _ => a e),
    sum_const,smul_eq_mul,mul_comm]

lemma Tight.cap (h : Tight F r) (e : nodes F ⊆ insert z B) :
    weight z F ≤ 2*(#B+r) := by
  have w := count_weight z F
  have u := h.size
  by_cases i : z ∈ nodes F
  · have := h.low z i
    have := card_le_card e
    have := card_insert_le z B
    omega
  have t : nodes F ⊆ B := fun _ j =>
    (mem_insert.mp (e j)).resolve_left (fun b => i (b ▸ j))
  have := card_le_card t
  omega

#print axioms weight_le
#print axioms count_weight
#print axioms Tight.cap
end Bounds614.Cycles
