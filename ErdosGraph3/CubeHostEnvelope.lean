import ErdosGraph3.CubeHostRigidity
import ErdosGraph3.CubeHostBand
import ErdosGraph3.CubeFibresLimitations

/-!
# Erdős 576. Both coefficients are sharp across all supported graphs

This permits arbitrary changes to the edges inside and
between the fibres, under the support and size conditions.
Only the comparison family of filled lifts uses a total
order. No conclusion for unrestricted graphs is assumed.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

variable {W : Type*} [Fintype W] {cls : U → W}

lemma order_host (H : Supported G f S R) :
    Fintype.card V = 2*Fintype.card U + #S := by
  have b : (↑(univ : Finset V) : Set V).MapsTo f (univ : Finset U) := fun _ _ => mem_univ _
  have w : #(@univ V _) = ∑ i, #(part f i) := card_eq_sum_card_fiberwise b
  have h : ∑ i, flag S i = #S := by
    simpa using flagged S (fun _ => 1)
  simp only [H.size,sum_add_distrib,h,sum_const,smul_eq_mul,card_univ] at w
  omega

theorem profile_bound (p : 2 ≤ q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R cls)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    q^3*(2*G.edgeSet.ncard + loops R)+(q+1)*#S^2 ≤
      q^3*(4*q^6+4*#S*q^2)+q^4*#S := by
  have b := mixing (by omega : 0 < q) size classes h reg sep S
  have a := regular_bound (Nat.pow_le_pow_left p 2) reg sym H no
  rw [size] at a
  have t := selected_le R S
  linarith only [b,Nat.mul_le_mul_left (q^3) a,Nat.mul_le_mul_left (q^3) t]

open Real

theorem host_envelope (p : 2 ≤ q)
    (size : Fintype.card U = q^4) (classes : Fintype.card W = q^2) (h : Thin R)
    (reg : ∀ x, count R x = q^2) (sep : Separates R cls)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G)
    (sz : n = Fintype.card V) :
    (G.edgeSet.ncard:ℝ) ≤ lead*n*√(n:ℝ) + nextTerm*n*√(√(n:ℝ)) + n/256 := by
  rw [order_host H,size] at sz
  apply envelope (P := q) (s := #S) (by exact_mod_cast (by omega : 1 ≤ q))
    (by positivity) (by exact_mod_cast sz)
  have t := profile_bound p size classes h reg sep sym H no
  rw [mul_add (q^3) (2*G.edgeSet.ncard)] at t
  have u : q^3*(2*G.edgeSet.ncard)+(q+1)*#S^2 ≤
      q^3*(4*q^6+4*#S*q^2)+q^4*#S := by omega
  exact_mod_cast u

#print axioms order_host
#print axioms profile_bound
#print axioms host_envelope
end Bounds576.Host
