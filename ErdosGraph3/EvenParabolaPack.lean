import ErdosGraph3.EvenParabolaSeparate

/-!
# Two sizes for the six-cycle construction

Use q or q+1 directions and split the smaller part.
The resulting bounds are valid over every finite field.
-/

noncomputable section
namespace Bounds572.Parabola
open Finset SimpleGraph Function
open scoped Classical

variable {F : Type} [Field F] {x y : F × F × F} {d a b : F} {m n t q : ℕ}

theorem both :
    Packing 3 (F × F × F) (Option F × F × F) (F × F) ∧
    Packing 3 (Option F × F × F) (F × F × F) (F × F) :=
  ⟨separate.pack,dual_packing (by decide) reduced⟩

theorem square : Packing 3 (F × F × F) (F × F × F) (F × F) :=
  directions (by decide) reduced (g := some) (fun _ _ e => Option.some.inj e)

variable (F) [Fintype F]
include F

theorem regular (u : Fintype.card F = q) (w : t < 3) (b : (t+1)*q^3 ≤ n) :
    t*q^4 ≤ ex n 3 := by
  have z := Fintype.card_pos (α := F)
  exact (square (F := F)).power (d := 2) w (by omega : 0 < q)
    (by simp [u];ring) (by simp [u];ring) (by simp [u];ring) b

theorem larger (u : Fintype.card F = q) (w : t < 3) (b : (t+1)*q^3+q^2 ≤ n) :
    t*(q+1)*q^3 ≤ ex n 3 := by
  have z := Fintype.card_pos (α := F)
  have v : 0 < q := by omega
  have g := (both (F := F)).2.lower (n := n) w (by
    simp only [Fintype.card_prod,Fintype.card_option,u]
    convert b using 1
    ring)
  simp only [Fintype.card_prod,Fintype.card_option,u] at g
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q*q)
  convert g using 1
  ring

#print axioms both
#print axioms square
#print axioms regular
#print axioms larger
end Bounds572.Parabola
