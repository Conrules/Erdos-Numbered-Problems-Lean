import ErdosGraph3.JoinThetaHarmonic
import ErdosGraph3.JoinThetaLight

/-!
# An explicit two-part theta inequality

For parts of sizes a,b the bound is
(e − 2t(a+b))₊³ ≤ t(t−1) a²b².
The remainder is linear even when the two sides have
very different sizes.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

def load (G : SimpleGraph V) (m : ℕ) (p : V × V) :=
  share (D G p.1) m * share (D G p.2) m

lemma load_pos (G : SimpleGraph V) (m : ℕ) (p : V × V) : 0 ≤ load G m p :=
  mul_nonneg (share_range ..).1 (share_range ..).1

lemma load_lower (s : Parts G A B) (m : ℕ) :
    (G.edgeSet.ncard:ℝ) ≤ ∑ p ∈ box G A B, load G m p + (m:ℝ)*(#A+#B) := by
  have g (p : V × V) (h : p ∈ box G A B) :
      (1:ℝ) ≤ load G m p + m*(D G p.1:ℝ)⁻¹ + m*(D G p.2:ℝ)⁻¹ := by
    have e := (mem_box.mp h).2.2
    exact share_pair (card_pos.mpr ⟨_,mem_ns.mpr e⟩) (card_pos.mpr ⟨_,mem_ns.mpr e.symm⟩) m
  have l := sum_le_sum g
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← Finset.mul_sum,box_size s] at l
  linarith only [l,mul_le_mul_of_nonneg_left (inverse_left G A B) (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left (inverse_right G A B) (Nat.cast_nonneg (α := ℝ) m)]

lemma load_upper (f : ¬theta t ⊑ G) (s : Parts G A B) :
    (∑ p ∈ box G A B, load G (2*t) p)^3 ≤
      (((t-1)*t*#A^2*#B^2 : ℕ):ℝ) := by
  let z (p : V × V) := (D G p.1 - 2*t)*(D G p.2 - 2*t)
  have h : ∑ p ∈ box G A B, (z p:ℝ) ≤ (((t-1)*t*#A*#B:ℕ):ℝ) := by
    exact_mod_cast good_total f s
  have u := cube_sum (S := box G A B) (fun p _ => load_pos G (2*t) p)
    (a := fun p => (z p:ℝ)) (b := fun p => (D G p.1:ℝ)⁻¹) (c := fun p => (D G p.2:ℝ)⁻¹)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun _ _ => share_cube ..)
  exact (u.trans (mul_le_mul (mul_le_mul h (inverse_left G A B) (by positivity) (by positivity))
    (inverse_right G A B) (by positivity) (by positivity))).trans_eq (by push_cast; ring)

theorem unbalanced_theta (f : ¬theta t ⊑ G) (s : Parts G A B) :
    (G.edgeSet.ncard - 2*t*(#A+#B))^3 ≤ (t-1)*t*#A^2*#B^2 := by
  rcases le_total G.edgeSet.ncard (2*t*(#A+#B)) with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    simp
  have u := load_lower s (2*t)
  have q : ((G.edgeSet.ncard - 2*t*(#A+#B):ℕ):ℝ) ≤
      ∑ p ∈ box G A B, load G (2*t) p := by
    rw [Nat.cast_sub h,sub_le_iff_le_add]
    push_cast
    push_cast at u
    exact u
  exact_mod_cast (pow_le_pow_left₀ (by positivity) q 3).trans (load_upper f s)

#print axioms load_lower
#print axioms load_upper
#print axioms unbalanced_theta
end Bounds766.Join
