import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

/-!
# Seven layers from the complement of the Fano plane

Any two distinct rows of the symmetric incidence matrix have
two common positions. The seven signed labels make the product
of the four corresponding pair sums strictly negative. The
only possible prime divisors of the products are 2,3,5,7.
-/

noncomputable section
namespace Bounds766.Fano
open Finset
open scoped Classical

/-- Classes are the seven nonzero vectors in F₂³, indexed by their
binary values minus one. A pair is admissible if its dot product is one. -/
def layers : Fin 7 → Finset (Fin 7) :=
  ![{0,2,4,6},
  {1,2,5,6},
  {0,1,4,5},
  {3,4,5,6},
  {0,2,3,5},
  {1,2,3,4},
  {0,1,3,6}]

def allow (i j : Fin 7) : Prop := j ∈ layers i

instance (i j : Fin 7) : Decidable (allow i j) := by unfold allow; infer_instance

lemma flip : ∀ {i j}, allow i j → allow j i := by decide

lemma layer_count : ∀ i, #(layers i) = 4 := by decide

lemma diag_count : #(univ.filter fun i : Fin 7 => allow i i) = 4 := by decide

def left : Fin 7 → Fin 7 → Fin 7 :=
  ![![0,2,0,4,0,2,0],
  ![2,1,1,5,2,1,1],
  ![0,1,0,4,0,1,0],
  ![4,5,4,3,3,3,3],
  ![0,2,0,3,0,2,0],
  ![2,1,1,3,2,1,1],
  ![0,1,0,3,0,1,0]]

def right : Fin 7 → Fin 7 → Fin 7 :=
  ![![2,6,4,6,2,4,6],
  ![6,2,5,6,5,2,6],
  ![4,5,1,5,5,4,1],
  ![6,6,5,4,5,4,6],
  ![2,5,5,5,2,3,3],
  ![4,2,4,4,3,2,3],
  ![6,6,1,6,3,3,1]]

def label : Fin 7 → ℤ := ![7,3,-6,1,5,-4,-2]

def signed (i j : Fin 7) : ℤ :=
  (label i + label (left i j))*(label j + label (left i j))*
    ((label i + label (right i j))*(label j + label (right i j)))

def values : Finset ℕ := {3,8,15,24,36,120,168,180,360,1400}

set_option maxHeartbeats 1200000 in
lemma incidence : ∀ i j k, i ≠ j → allow i k → allow j k →
    k = left i j ∨ k = right i j := by decide

lemma range_label : ∀ i, -6 ≤ label i ∧ label i ≤ 7 := by decide

lemma distinct : ∀ i j, i ≠ j → label i ≠ label j := by decide

lemma no_zero : ∀ i j, allow i j → label i + label j ≠ 0 := by decide

set_option maxHeartbeats 1200000 in
lemma signs : ∀ i j, i ≠ j → signed i j < 0 ∧ (signed i j).natAbs ∈ values := by decide

#print axioms flip
#print axioms layer_count
#print axioms diag_count
#print axioms incidence
#print axioms no_zero
#print axioms signs
end Bounds766.Fano
