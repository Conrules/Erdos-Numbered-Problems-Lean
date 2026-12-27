import ErdosGraph3.OctetStars

/-!
# Coverage tests for a fifth and a sixth row

Every specified symbol in every row must occur. For the four
starting rows we read the possible symbols from the union of
column bit sets. For an added row we fix its symbol first.
-/

namespace Bounds811.Octet
open Finset

def covers (w : ℕ) :=
  colors.all fun x =>
    let m := 2^x.val
    decide (0 < w &&& colA m ∧ 0 < w &&& colB m ∧
      0 < w &&& colC m ∧ 0 < w &&& colD m)

def fifth (q : Quad) (u : Star) :=
  let f := extendWord q u
  (colors.all fun x => decide (0 < f x)) && covers (collect f)

def both (q : Quad) (u v : Star) (s : ℕ) (x y : I) :=
  if x != y && side s x == side s y then
    extendWord q u x &&& extendWord q v y else 0

def sixth (q : Quad) (u v : Star) (s : ℕ) :=
  let f := both q u v s
  (colors.all fun x => colors.any fun y => decide (0 < f x y)) &&
  (colors.all fun y => colors.any fun x => decide (0 < f x y)) &&
    covers (collect fun x => collect (f x))

variable {V : Type*} [Fintype V] (b : Base V) {x y : I}

theorem Base.shows {w : ℕ} (h : ∀ z, w.testBit (b.bit z) = true) : covers w := by
  apply List.all_eq_true.mpr
  intro t _
  have ht : side (2^t.val) t := Nat.testBit_two_pow_self
  apply decide_eq_true
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := b.F.hit b.i t
    apply positive_word (i := b.bit z)
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h z,liftA (by rw [hz]; exact ht)⟩
  · obtain ⟨z,hz⟩ := b.F.hit b.j t
    apply positive_word (i := b.bit z)
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h z,liftB (by rw [hz]; exact ht)⟩
  · obtain ⟨z,hz⟩ := b.F.hit b.k t
    apply positive_word (i := b.bit z)
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h z,liftC (by rw [hz]; exact ht)⟩
  · obtain ⟨z,hz⟩ := b.F.hit b.l t
    apply positive_word (i := b.bit z)
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨h z,liftD (by rw [hz]; exact ht)⟩

theorem Base.fifth (hx : b.Other x) : Octet.fifth b.first (b.star x) := by
  unfold Octet.fifth
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro t _
    obtain ⟨z,hz⟩ := b.F.hit x t
    rw [← hz]
    exact decide_eq_true (positive_word (b.extend_hit hx z))
  apply b.shows
  intro z
  exact bit_collect (b.F.val x z) (b.extend_hit hx z)

theorem Base.both_hit (hx : b.Other x) (hy : b.Other y) (hne : x ≠ y) (z : V) :
    (both b.first (b.star x) (b.star y) (b.F.wall x y) (b.F.val x z)
      (b.F.val y z)).testBit (b.bit z) := by
  have h₁ := b.F.apart x y hne z
  have h₂ := b.F.linked x y hne z
  simp only [both,bne_iff_ne.mpr h₁,h₂,beq_self_eq_true,Bool.and_self,if_true,
    Nat.testBit_and,b.extend_hit hx z,b.extend_hit hy z]

theorem Base.sixth (hx : b.Other x) (hy : b.Other y) (hne : x ≠ y) :
    Octet.sixth b.first (b.star x) (b.star y) (b.F.wall x y) := by
  unfold Octet.sixth
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩,b.shows ?_⟩
  · intro t _
    obtain ⟨z,hz⟩ := b.F.hit x t
    rw [← hz]
    exact List.any_eq_true.mpr ⟨b.F.val y z,in_colors _,
      decide_eq_true (positive_word (b.both_hit hx hy hne z))⟩
  · intro t _
    obtain ⟨z,hz⟩ := b.F.hit y t
    rw [← hz]
    exact List.any_eq_true.mpr ⟨b.F.val x z,in_colors _,
      decide_eq_true (positive_word (b.both_hit hx hy hne z))⟩
  intro z
  exact bit_collect (b.F.val x z) (bit_collect (b.F.val y z) (b.both_hit hx hy hne z))

#print axioms Base.shows
#print axioms Base.fifth
#print axioms Base.sixth
end Bounds811.Octet
