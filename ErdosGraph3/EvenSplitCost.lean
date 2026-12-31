import ErdosGraph3.EvenSplitPrime
import ErdosGraph3.EvenSplitFamilies

/-!
# The geometric sum of the palette sizes

Use n+1 vertices in the induction. This makes each part
fit into ⌊n/2⌋+1 vertices. Small orders cost only a fixed
additive constant, removed by allowing a slight loss.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

open Filter Real
open scoped Topology
variable {a b c x y : ℝ}

theorem ScaleFamily.cost (h : ScaleFamily d m) (z : 2 ≤ d)
    (u : 0 < m) (w : expense m < a) :
    ∃ K : ℕ, ∀ n : ℕ, ∃ k : ℕ, Admits d (n+1) k ∧ (k:ℝ) ≤ a*(n:ℝ)^(power m) + K := by
  obtain ⟨b,e,r⟩ := choose_ratio u w
  obtain ⟨N,y⟩ := eventually_atTop.1 (prime m e)
  have s := (expense_pos u).trans w
  refine ⟨2*N+1,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases g : n ≤ 2*N
    · refine ⟨n+1,stars z _,?_⟩
      refine (show (↑(n+1:ℕ):ℝ) ≤ ↑(2*N+1:ℕ) by exact_mod_cast Nat.succ_le_succ g).trans ?_
      exact le_add_of_nonneg_left (by positivity)
    obtain ⟨k,c,t⟩ := ih (n/2) (by omega)
    obtain ⟨p,x,v,l⟩ := y (n/2) (by omega)
    have b := h p ((isPrimePow_nat_iff p).mpr ⟨p,1,x,by decide,pow_one p⟩) _ k v c
    refine ⟨p^m+k,b.mono (by omega) le_rfl,?_⟩
    rw [Nat.cast_add,Nat.cast_pow]
    linarith only [t,l,half_cost u r s n]

theorem ScaleFamily.budget (h : ScaleFamily d m) (z : 2 ≤ d)
    (u : 0 < m) (w : expense m < a) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, Admits d (n+1) k ∧ (k:ℝ) ≤ a*(n:ℝ)^(power m) := by
  obtain ⟨b,e,i⟩ := exists_between w
  obtain ⟨K,y⟩ := h.cost z u e
  have l : Tendsto (fun n : ℕ => (n:ℝ)^(power m)) atTop atTop :=
    (tendsto_rpow_atTop (power_pos u)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(l.const_mul_atTop (sub_pos.mpr i)).eventually
    (eventually_ge_atTop (K:ℝ))] with n j
  obtain ⟨k,c,b⟩ := y n
  exact ⟨k,c,by linarith only [b,j]⟩

#print axioms ScaleFamily.cost
#print axioms ScaleFamily.budget
end Bounds555
