import ErdosGraph3.CubePairPredict
import ErdosGraph3.CubeTotal

/-!
# A square inequality with exact slack

Let e be the number of present edges of a square and w its
number of present two-edge paths. Then 3w - 2e is at most four
times the full-square indicator. Equality holds exactly on empty,
three-edge and full squares. We keep the entire nonnegative slack
and allow the two axes to coincide for the degree calculation.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {V : Type*} [LinearOrder V] {f : Rules V}
  {i j : V} {x : Finset V}

def localGap (a b c d : Prop) :=
  4 * ind (a ∧ b ∧ c ∧ d) + 2 * (ind a + ind b + ind c + ind d) -
    3 * ((ind a+ind b)*(ind c+ind d))

def gap (f : Rules V) (i j : V) (x : Finset V) :=
  localGap (f i x = 1) (f i (toggle j x) = 1) (f j x = 1) (f j (toggle i x) = 1)

def MissingRule (f : Rules V) :=
  ∀ i j x, f i x ≠ 1 → (f i (toggle j x) ≠ 1 ↔ f j x ≠ 1)

def Tight (f : Rules V) := ∀ i j x, gap f i j x = 0

theorem localGap_nn (a b c d : Prop) : 0 ≤ localGap a b c d := by
  by_cases u : a <;> by_cases v : b <;> by_cases w : c <;> by_cases z : d <;>
    norm_num [localGap,ind,u,v,w,z]

theorem gap_nn (f : Rules V) (i j : V) (x : Finset V) : 0 ≤ gap f i j x :=
  localGap_nn _ _ _ _

theorem zero_iff (a b c d : Prop) :
    localGap a b c d = 0 ↔
      (¬a → (¬b ↔ ¬c)) ∧ (¬b → (¬a ↔ ¬c)) ∧
      (¬c → (¬d ↔ ¬a)) ∧ (¬d → (¬c ↔ ¬a)) ∧ (¬b → (¬a ↔ ¬d)) := by
  by_cases u : a <;> by_cases v : b <;> by_cases w : c <;> by_cases z : d <;>
    norm_num [localGap,ind,u,v,w,z]

theorem tight_iff [Fintype V] (b : Blind univ f) : Tight f ↔ MissingRule f := by
  constructor
  · intro t i j x
    exact ((zero_iff _ _ _ _).mp (t i j x)).1
  intro g i j x
  apply (zero_iff _ _ _ _).mpr
  refine ⟨g i j x,?_,g j i x,?_,?_⟩
  · have r := g i j (toggle j x)
    rwa [toggle_twice,b.toggle (mem_univ j)] at r
  · have r := g j i (toggle i x)
    rwa [toggle_twice,b.toggle (mem_univ i)] at r
  have r := g i j (toggle j (toggle i x))
  rw [toggle_twice,b.toggle (mem_univ i),b.toggle (mem_univ j),
    toggle_comm j i,b.toggle (mem_univ i)] at r
  exact r

def edge (f : Rules V) (i : V) (x : Finset V) := ind (f i x = 1)

theorem gap_eq (f : Rules V) (i j : V) (x : Finset V) :
    gap f i j x =
      4 * ind (both f i j x) + 2 * (edge f i x + edge f i (toggle j x) +
        edge f j x + edge f j (toggle i x)) -
      3 * ((edge f i x+edge f i (toggle j x))*(edge f j x+edge f j (toggle i x))) := by
  simp only [gap,localGap,both,twin_iff,and_assoc,edge]

end Dense

#print axioms Dense.localGap_nn
#print axioms Dense.zero_iff
#print axioms Dense.tight_iff
end Bounds86
