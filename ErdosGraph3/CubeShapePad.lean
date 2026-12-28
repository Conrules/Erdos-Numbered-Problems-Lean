import ErdosGraph3.CubeShapeLift

/-!
# Proportionate replication and padding of a cube rule

The rule keeps every edge in a spare direction. For m base
directions and n ≥ m, repeating each direction floor(n/m)
times preserves a density lower bound. Fewer than m spare
directions contribute at most 2mn to the total square test.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

def allOn (n : ℕ) : Rules (Fin n) := fun _ _ => 1

theorem on_blind (n : ℕ) : Blind univ (allOn n) := fun _ _ _ => rfl

theorem on_edge (i : Fin n) : present (allOn n) i = 1 := by
  rw [present,show edge (allOn n) i = fun _ => 1 by funext x; simp [edge,allOn,ind],
    (uniform _).const]

theorem max_mass (g : Rules (Fin n)) : mass g ≤ n := by
  calc
    mass g ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum fun i _ => unit_rule g i
    _ = n := by simp

theorem deficit (g : Rules (Fin n)) (S : Finset (Fin n)) :
    pairs (whole g) univ ≤ pairs (whole g) S + (n:ℝ)^2 - (S.card:ℝ)^2 := by
  let h := fun i j => 1 - whole g i j
  have u (i j) : 0 ≤ h i j := sub_nonneg.mpr (unit_pair g i j)
  have a : pairs h S ≤ pairs h univ := by
    unfold pairs
    refine le_trans (sum_le_sum (g := fun i => ∑ j, h i j) fun i _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => u i j) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      sum_nonneg fun j _ => u i j
  simp only [pairs,h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_fin] at a
  unfold pairs
  linarith only [a]

theorem pad_mass (D : Plan m n d) (hp : p ≤ 1) (v : p*m ≤ mass f) :
    p*n ≤ mass (D.embed f (allOn n)) := by
  rw [D.mass_embed]
  simp only [on_edge,sum_const,nsmul_eq_mul,mul_one]
  have t : (m:ℝ)*d + D.spare.card = n := by exact_mod_cast D.add_sizes
  rw [← t]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) D.spare.card)]

theorem pad_area (D : Plan m n d) (z : D.spare.card ≤ m) (u : 0 ≤ q)
    (v : area f ≤ q*m^2) : area (D.embed f (allOn n)) ≤ q*n^2 + 2*m*n := by
  have a := deficit (D.embed f (allOn n)) D.used
  rw [D.area_used,D.size,Nat.cast_mul] at a
  have b : (m:ℝ)*d + D.spare.card = n := by exact_mod_cast D.add_sizes
  have e : (m:ℝ)*d ≤ n := by linarith only [b,Nat.cast_nonneg (α := ℝ) D.spare.card]
  have l : (n:ℝ) - m*d ≤ m := by
    linarith only [b,show (D.spare.card:ℝ) ≤ m by exact_mod_cast z]
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) u
  unfold area
  linarith only [c,a,mul_le_mul_of_nonneg_left v (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_right l (show (0:ℝ) ≤ n + m*d by positivity),
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) m)]

theorem pad (hm : 0 < m) (h : m ≤ n) (b : Blind univ f)
    (hp : p ≤ 1) (u : 0 ≤ q) (v : p*m ≤ mass f) (w : area f ≤ q*m^2) :
    ∃ g : Rules (Fin n), Blind univ g ∧ p*n ≤ mass g ∧ area g ≤ q*n^2 + 2*m*n := by
  let D := plan hm (Nat.div_pos h hm) (Nat.mul_div_le n m)
  have z : D.spare.card ≤ m := by
    have y := D.add_sizes
    have t := Nat.mod_add_div n m
    have e := Nat.mod_lt n hm
    omega
  exact ⟨_,D.embed_blind b (on_blind _),pad_mass D hp v,pad_area D z u w⟩

end Shape

#print axioms Shape.deficit
#print axioms Shape.pad_mass
#print axioms Shape.pad_area
#print axioms Shape.pad
end Bounds86
