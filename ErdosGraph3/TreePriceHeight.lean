import ErdosGraph3.TreePriceEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A logarithmic saving in the height of a tree colouring

For capacities a and b the correction is a power of 1+log(ab),
with an extra factor depending on their ratio. In particular,
the maximum height is subquadratic in the diagonal target.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}


open Bounds86 Finset

lemma formula (p : 0 < m) (q : 0 < n) :
    weight m n = (m:ℝ)*n / (1+log ((m:ℝ)*n))^(1/100000:ℝ) *
      exp (-((log n-log m)^2/(400*(1+log ((m:ℝ)*n))))) := by
  have sm := (spacing p q).1
  have e : 1+log ((m:ℝ)*n) = space m n := by
    rw [log_mul (by positivity) (by positivity),space,add_assoc]
  have w : 0 < space m n := by linarith
  rw [e,weight,curve,←exp_log (by positivity : (0:ℝ) < m*n),
    rpow_def_of_pos w,←exp_sub,←exp_add]
  congr 1
  rw [log_mul (by positivity) (by positivity),space,gap]
  ring

lemma diagonal (p : 0 < k) :
    weight k k = (k:ℝ)^2 / (1+2*log k)^(1/100000:ℝ) := by
  rw [formula p p,log_mul (by positivity) (by positivity),←two_mul,sub_self]
  simp [sq]

def Has (c : Finset V → Bool) (S : Finset V) (k : ℕ) :=
  ∃ X ⊆ S, #X = k ∧ ∃ z, MonoOn 3 c X z

omit [DecidableEq V] in
lemma below (v : ¬ Has c S k) (z : Bool) : cap c z S < k := by
  by_contra! g
  obtain ⟨U,u,q,h⟩ := attained c z S
  obtain ⟨X,x,t⟩ := exists_subset_card_eq (g.trans_eq q.symm)
  exact v ⟨X,x.trans u,t,z,fun E i => h E (i.trans x)⟩

theorem height (g : Tree e c h S) (p : 2 ≤ k) (a : ¬Has c S (k+1)) :
    (h:ℝ)+1 ≤ (k:ℝ)^2 / (1+2*log k)^(1/100000:ℝ) := by
  have t : Fits e c h k k := ⟨S,g,Nat.le_of_lt_succ (below a false),
    Nat.le_of_lt_succ (below a true)⟩
  rw [←diagonal (by omega : 0 < k)]
  exact t.bound (by omega) envelope

theorem height_coarse (g : Tree e c h S) (p : 2 ≤ k) (a : ¬Has c S k) :
    (h:ℝ)+1 ≤ (k:ℝ)^2 / (1+2*log k)^(1/100000:ℝ) := by
  have t : Fits e c h k k := ⟨S,g,(below a false).le,(below a true).le⟩
  rw [←diagonal (by omega : 0 < k)]
  exact t.bound (by omega) envelope

#print axioms formula
#print axioms height
#print axioms height_coarse
end Bounds564.Profile
