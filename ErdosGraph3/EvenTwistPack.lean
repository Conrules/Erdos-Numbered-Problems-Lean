import ErdosGraph3.EvenTwistShort

/-!
# Packings from the fifth coordinate

With all q+1 directions, place the copies on the smaller
side. With q directions both sides have q^5 vertices.
The number of colours is q^4 in both cases.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {m n k t q : ℕ}

variable [NeZero k]

theorem both (h : 2 ≤ k) (g : k ≤ 5) :
    Packing k (Point F) (Option F × Index F) (Index F) ∧
    Packing k (Option F × Index F) (Point F) (Index F) :=
  ⟨packing (f := label) h (fun m _ w l => reduced m w (l.trans g)),
    dual_packing (f := label) h (fun m _ w l => reduced m w (l.trans g))⟩

theorem square (h : 2 ≤ k) (g : k ≤ 5) :
    Packing k (Point F) (Point F) (Index F) :=
  directions (f := label) h (fun m _ w l => reduced m w (l.trans g))
    (g := some) (fun _ _ e => Option.some.inj e)

variable (F) [Fintype F]
include F

theorem regular (h : 2 ≤ k) (g : k ≤ 5) (u : Fintype.card F = q)
    (w : t < k) (b : (t+1)*q^5 ≤ n) : t*q^6 ≤ ex n k := by
  have z := Fintype.card_pos (α := F)
  exact (square (F := F) h g).power (d := 4) w (by omega : 0 < q)
    (by simp [Point,u];ring) (by simp [Point,u];ring) (by simp [Index,u];ring) b

theorem larger (h : 2 ≤ k) (g : k ≤ 5) (u : Fintype.card F = q)
    (w : t < k) (b : (t+1)*q^5+q^4 ≤ n) : t*(q+1)*q^5 ≤ ex n k := by
  have z := Fintype.card_pos (α := F)
  have v : 0 < q := by omega
  have j := (both (F := F) h g).2.lower (n := n) w (by
    simp only [Point,Index,Fintype.card_prod,Fintype.card_option,u]
    convert b using 1
    ring)
  simp only [Point,Index,Fintype.card_prod,Fintype.card_option,u] at j
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < q*(q*(q*q)))
  convert j using 1
  ring

#print axioms both
#print axioms square
#print axioms regular
#print axioms larger
end Bounds572.Twist
