import ErdosGraph3.SkewProfileWeights

/-!
# Eliminating the internal edge loss

Subdivide every phase into many equal groups with the same
tolerance before applying the asymptotic estimate.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

lemma length_stretch (r : ℕ) (L : List ℝ) :
    (stretch r L).length = r*L.length := by
  induction L with
  | nil => simp [stretch]
  | cons p L ih =>
    rw [stretch,List.length_append,List.length_replicate,ih,List.length_cons]
    ring

lemma cost_stretch (r : ℕ) (L : List ℝ) : cost (stretch r L) = r*cost L := by
  induction L with
  | nil => simp [stretch,cost]
  | cons p L ih =>
    rw [stretch,cost_repeat,ih,cost]
    ring

lemma weight_stretch (r : ℕ) (L : List ℝ) :
    weighted (stretch r L) = (r:ℝ)^2 * weighted L := by
  induction L with
  | nil => simp [stretch,weighted]
  | cons p L ih =>
    rw [stretch,repeat_head,length_stretch,ih,weighted,Nat.cast_mul]
    ring

theorem weighted_profile (a : proper L) (h : weighted L < α*(L.length:ℝ)^2)
    (p : 0 < c) (f : c*(2*cost L) < L.length) : below α c := by
  have q := sub_pos.mpr h
  obtain ⟨r,u⟩ := exists_nat_gt (L.length / (α*(L.length:ℝ)^2 - weighted L))
  have v : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) u
  have b := proper_stretch r a
  refine profile b ?_ p ?_
  · have g := bias_le b
    rw [weight_stretch] at g
    rw [slack,length_stretch,Nat.cast_mul]
    linarith only [g,mul_lt_mul_of_pos_left ((div_lt_iff₀ q).mp u) v]
  rw [cost_stretch,length_stretch,Nat.cast_mul]
  linarith only [mul_lt_mul_of_pos_left f v]
#print axioms cost_stretch
#print axioms weight_stretch
#print axioms weighted_profile
end Bounds563.Profile
