import ErdosGraph3.StarCubicArithmetic

/-!
# The 310-vertex obstruction and the 384-vertex restrictions

At 310 vertices the upper bound follows. At 384 vertices
any counterexample must have every edge in a triangle and
a small weighted sum of the second and third mixed traces.
This does not exclude that order.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

theorem degree18 (h : Near G 17 3) :
    False := by
  have sz : Fintype.card V = 310 := h.size
  have ht := sqrt_nonneg (17:ℝ)
  have tm := sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  obtain ⟨a,o,w⟩ := test h (t := √17) (by decide) (by decide) ht (by simp)
  have b := sparse h (by decide) (by decide)
  have c := h.three_hubs (by decide)
  have p := h.three_second
  have q := third_cap h
  rw [h.three_first (by decide)] at q
  rw [sz] at w b c p q
  push_cast at w b c p q
  exact arithmetic18 (Nat.cast_nonneg _) (second_nonneg G) (third_bound h).1
    b c p q ht tm o w

theorem degree20 (h : Near G 19 3) :
    #(heavy G 2) = 0 ∧ 114*second G + 5*third G ≤ 14000 := by
  have sz : Fintype.card V = 384 := h.size
  have ht := sqrt_nonneg (19:ℝ)
  have tm := sq_sqrt (by norm_num : (0:ℝ) ≤ 19)
  obtain ⟨a,o,w⟩ := test h (t := √19) (by decide) (by decide) ht (by simp)
  have b := sparse h (by decide) (by decide)
  have c := h.three_hubs (by decide)
  have p := h.three_second
  have q := third_cap h
  rw [h.three_first (by decide)] at q
  rw [sz] at w b c p q
  push_cast at w b c p q
  obtain ⟨_,l,r⟩ := arithmetic20 (Nat.cast_nonneg _) (second_nonneg G) (third_bound h).1
    b c p q ht tm o w
  have e := triangle h (by decide)
  rw [sz] at e
  have y : #(heavy G 2) < 3 := by exact_mod_cast l
  exact ⟨by omega,r⟩

theorem no_310 (g : Thin G) (s : Fintype.card V = 310)
    (i : ∀ x, 18 ≤ G.degree x) : False :=
  degree18 (regular g s (by decide) i)

theorem upper_292 : ramsey 292 ≤ 310 :=
  ramsey_upper (d := 18) rfl fun _ g => no_310 g (Fintype.card_fin _)

theorem threshold_310 : force4 310 ≤ 18 :=
  force4_upper fun _ g => no_310 g (Fintype.card_fin _)

theorem no_unpaired (h : Near G 19 3) (x : V) : #(unpaired G x) = 0 := by
  have b := (degree20 h).1
  have a := h.three_level (by decide) x
  rcases a with a|a
  · exact a
  have p := card_pos.mpr ⟨x,mem_heavy.mpr a.ge⟩
  omega

theorem every_edge (h : Near G 19 3) (b : G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  by_contra! bad
  have f := (gap_iff (G := G)).mpr (show x ≠ y ∧ ∀ z, G.Adj x z → ¬ G.Adj y z from
    ⟨b.ne,bad⟩)
  have p := card_pos.mpr ⟨y,mem_unpaired.mpr ⟨b,f⟩⟩
  rw [no_unpaired h] at p
  omega

end EvenDegree
#print axioms EvenDegree.degree18
#print axioms EvenDegree.degree20
#print axioms EvenDegree.upper_292
#print axioms EvenDegree.threshold_310
#print axioms EvenDegree.every_edge
end Bounds552.Cubic
