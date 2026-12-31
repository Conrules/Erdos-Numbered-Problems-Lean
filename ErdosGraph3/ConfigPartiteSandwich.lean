import ErdosGraph3.ConfigPartiteExtract
import ErdosGraph3.ConfigPartiteForce

/-!
# A finite comparison of Erdős 1157, 1158 and 714

At v=rq and s=q^r, the configuration and box problems are
within the factor r^r/r! for every order. For graphs the
factor is two and the box problem is precisely Erdős 714.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

theorem lower (p : 0 < r) (w : 0 < v/r) (n : ℕ) :
    boxNumber n r (v/r) * r.factorial ≤ r^r * ex n r v (volume r v) := by
  obtain ⟨A,u,h,k⟩ := achieves n r w
  rw [← k]
  refine extraction p u ?_
  intro χ
  exact le_ex_of_not (u.sub (filter_subset _ _)) (fun b => h (force p w u b))

theorem sandwich (p : 0 < r) (w : 0 < q) (n : ℕ) :
    boxNumber n r q * r.factorial ≤ r^r * ex n r (r*q) (q^r) ∧
      ex n r (r*q) (q^r) ≤ boxNumber n r q := by
  have h : 0 < r*q/r := by rwa [Nat.mul_div_cancel_left _ p]
  have b := lower p h n
  rw [Nat.mul_div_cancel_left _ p,multiple p] at b
  exact ⟨b,Bounds1158.compare n r q⟩

theorem graph_comparison (w : 0 < q) (n : ℕ) :
    Bounds714.exPair n q ≤ 2*ex n 2 (2*q) (q^2) ∧
      ex n 2 (2*q) (q^2) ≤ Bounds714.exPair n q := by
  have a := sandwich (by decide : 0 < 2) w n
  rw [Bounds714.equivalent,Nat.factorial_two] at a
  unfold Bounds714.exPair
  omega

#print axioms lower
#print axioms sandwich
#print axioms graph_comparison
end Bounds1157.Partite
