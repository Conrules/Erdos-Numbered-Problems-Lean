import ErdosGraph3.CubeSigningCount

/-!
# An arithmetic obstruction to reaching the bound

Let t be the odd part of r. Exact attainment forces t to
divide n−1. Together with parity this gives the spacing
2t about r²+1.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

variable {m t d : ℕ}

theorem square_parity (r : ℕ) : r^2%2 = r%2 := by
  rw [sq,Nat.mul_mod]
  rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with h|h <;> rw [h]

theorem around_parity (e : Around r d n) : n%2 ≠ r%2 := by
  have h := square_parity r
  unfold Around at e
  omega

theorem necessary (o : Odd t) (d : t ∣ r)
    (e : 8*r*m+2^n = Signing.limit n r) : t ∣ n-1 := by
  have g : t ∣ 8*r*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
  have a : 2^n*(n+2*r*n+r^2-1) = 8*r*m := by
    unfold Signing.limit at e
    rw [Nat.mul_sub,mul_one,← e,Nat.add_sub_cancel]
  rw [← a] at g
  have h : Nat.Coprime t (2^n) := (Nat.coprime_two_right.mpr o).pow_right n
  have j := h.dvd_of_dvd_mul_left g
  have k : t ∣ 2*r*n+r^2 :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
      (by rw [sq]; exact dvd_mul_of_dvd_left d _)
  rw [show n-1 = (n+2*r*n+r^2-1) - (2*r*n+r^2) by omega]
  exact Nat.dvd_sub j k

theorem express (o : Odd t) (h : t ∣ d) (e : d%2 = 0) :
    ∃ a : ℕ, d = 2*(t*a) := by
  have s : 2 ∣ d := Nat.dvd_of_mod_eq_zero e
  have g := (Nat.coprime_two_left.mpr o).mul_dvd_of_dvd_of_dvd s h
  obtain ⟨a,l⟩ := g
  exact ⟨a,l.trans (mul_assoc _ _ _)⟩

theorem spacing (p : 0 < n) (q : n%2 ≠ r%2) (o : Odd t)
    (l : t ∣ r) (h : t ∣ n-1) : ∃ a : ℕ, Around r (t*a) n := by
  have z : t ∣ r^2 := by rw [sq]; exact dvd_mul_of_dvd_left l _
  have v := square_parity r
  rcases le_total (r^2+1) n with u|u
  · obtain ⟨a,g⟩ := express o (Nat.dvd_sub h z) (by omega)
    exact ⟨a,Or.inl (by omega)⟩
  obtain ⟨a,g⟩ := express o (Nat.dvd_sub z h) (by omega)
  exact ⟨a,Or.inr (by omega)⟩

end Signing

#print axioms Signing.around_parity
#print axioms Signing.necessary
#print axioms Signing.express
#print axioms Signing.spacing
end Bounds86
