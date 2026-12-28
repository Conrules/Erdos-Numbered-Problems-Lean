import ErdosGraph3.CubeRigidContinue

/-!
# The four-block parity construction

An arbitrary coordinate partition into four equal blocks can
be used in the binary three-cube construction. At the origin,
block zero is missing, and the other blocks have the transition
cycle 1 → 3 → 2 → 1. Each word is missing exactly one block.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

open Bounds86.Dense
variable {a : Fin n → Fin 4}

def block (a : Fin n → Fin 4) (k : Fin 4) := univ.filter fun i => a i = k

def EqualBlocks (d : ℕ) (a : Fin n → Fin 4) := ∀ k, (block a k).card = d

def state (a : Fin n → Fin 4) (x : Finset (Fin n)) := ∑ i ∈ x, Dense.step (a i)

def code (a : Fin n → Fin 4) : Rules (Fin n) :=
  fun i x => if a i = label (state a x) then 0 else 1

@[simp] theorem mem_block {c : Fin 4} : i ∈ block a c ↔ a i = c := by simp [block]

theorem state_toggle (a : Fin n → Fin 4) (i : Fin n) (x : Finset (Fin n)) :
    state a (toggle i x) = state a x + Dense.step (a i) := by
  by_cases h : i ∈ x
  · rw [toggle,if_pos h]
    have w : state a (x.erase i) + Dense.step (a i) = state a x :=
      sum_erase_add _ (fun k => Dense.step (a k)) h
    rw [← w,add_assoc,double,add_zero]
  rw [toggle,if_neg h,state,sum_insert h,add_comm]
  rfl

theorem code_zero : code a i x ≠ 1 ↔ a i = label (state a x) := by
  unfold code
  split <;> simp_all

theorem code_blocks (a : Fin n → Fin 4) (x : Finset (Fin n)) :
    lost (code a) x = block a (label (state a x)) := by
  ext j
  rw [mem_lost,code_zero,mem_block]

theorem code_flip : label (state a (toggle i x)) = label (state a x) ↔ code a i x ≠ 1 := by
  rw [state_toggle,fixed_label,code_zero,eq_comm]

theorem code_law (a : Fin n → Fin 4) : Law (code a) := by
  constructor
  · intro i _ x
    by_cases h : i ∈ x
    · rw [insert_eq_of_mem h]
    have e : code a i (toggle i x) ≠ 1 ↔ code a i x ≠ 1 := by
      rw [← code_flip,toggle_twice,eq_comm,code_flip]
    rw [toggle,if_neg h] at e
    exact (show ∀ p q : ZMod 2, (p ≠ 1 ↔ q ≠ 1) → p = q by decide) _ _ e
  intro i j x e
  rw [code_zero,← code_flip,code_zero.mp e,eq_comm]

theorem code_degree (b : EqualBlocks d a) (x : Finset (Fin n)) :
    (lost (code a) x).card = d := by rw [code_blocks,b _]

theorem code_packed (b : EqualBlocks d a) (p : 0 < d) (h : n = 4*d) : PackedLaw d (code a) :=
  ⟨code_law a,p,h.le,fun _ => (code_degree b _).ge⟩

def cycle (c : Fin 4) := label (Dense.step c)

theorem cycle_values : cycle 0 = 0 ∧ cycle 1 = 3 ∧ cycle 2 = 1 ∧ cycle 3 = 2 := by decide

theorem code_origin (a : Fin n → Fin 4) : lost (code a) ∅ = block a 0 := by
  rw [code_blocks,state,sum_empty,show label 0 = 0 by decide]

theorem code_near (a : Fin n → Fin 4) (i : Fin n) :
    out (code a) ∅ i = block a (cycle (a i)) := by
  rw [out,code_blocks,state_toggle,state,sum_empty,zero_add]
  rfl

end Rigid

#print axioms Rigid.code_blocks
#print axioms Rigid.code_law
#print axioms Rigid.code_packed
#print axioms Rigid.code_near
end Bounds86
