import ErdosGraph3.CubeChromaExact

/-!
# One color in an iterated construction

A base cube of dimension m has constant missing degree d.
Write s = 2ʳ. Iterating the four-block construction r times
makes the new dimension s²m. We retain the separate formula
for the red square count, including the diagonal.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Envelope

open Bounds86.Chroma Bounds86.Shape

variable {m d r : ℕ} {x y s : ℝ}

def count (s m d : ℝ) := 2*s^2*(m/2-d)^2 + s*((m-d)^2-m^2/2)

theorem scale (r : ℕ) : (4:ℝ)^r = ((2:ℝ)^r)^2 := by
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

theorem front_eq (r : ℕ) (m d : ℝ) :
    front r ((m-d)*(m-3*d)) (d^2) = count (2^r) m d := by
  rw [front,scale,count]
  ring

theorem construct (h : 4*d ≤ m) (r : ℕ) :
    ∃ f : Rules (Fin (4^r*m)), Blind univ f ∧
      2 * mass f = ((2:ℝ)^r)^2*m + 2^r*(m-2*(d:ℝ)) ∧
      area f = count (2^r) m d := by
  obtain ⟨f,t⟩ := family h r
  obtain ⟨e,u,_⟩ := t.counts
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale] at e
  rw [front_eq] at u
  exact ⟨f,t.blind,e,u⟩

theorem grid (hm : 0 < m) (h : 4*d ≤ m) (r : ℕ)
    (z : (d:ℝ) ≤ (1/2 - 2^r*x)*m) :
    profile (1/2+x) * (((2:ℝ)^r)^2*m)^2 ≤ count (2^r) m d := by
  obtain ⟨f,b,e,t⟩ := construct h r
  have u : (1/2+x)*((4^r*m:ℕ):ℝ) ≤ mass f := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale]
    linarith only [e,mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2^r)]
  have a := Shape.test (by positivity) b u
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,scale,t] at a
  exact a

end Envelope

#print axioms Envelope.front_eq
#print axioms Envelope.construct
#print axioms Envelope.grid
end Bounds86
