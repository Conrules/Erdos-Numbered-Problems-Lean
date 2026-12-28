import ErdosGraph3.CubeLayerCount
import ErdosGraph3.CubeMoment

/-!
# Real-valued directional scores on the lower endpoints

Both signs of actual edges and their conditional expectations
satisfy the constraints below. The positive part of the sum on a
pair replaces the indicator of a double. We normalize by two so
that both descriptions agree on signs.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

abbrev Scores (V : Type*) := V → Finset V → ℝ

namespace Soft

variable {V : Type*} [LinearOrder V] {I : Finset V} {v : Scores V} {i a : V}

structure Valid (I : Finset V) (v : Scores V) : Prop where
  bound : ∀ i ∈ I, ∀ x, |v i x| ≤ 1
  off : ∀ i ∈ I, ∀ x, i ∈ x → v i x = 0
  swap : ∀ i ∈ I, ∀ a ∈ I, ∀ b ∈ I, SameSide i a b →
    ∀ x : Finset V, a ∉ x → b ∉ x → v i (insert a x) = v i (insert b x)

def hit (v : Scores V) (i a : V) (x : Finset V) : ℝ :=
  if a ∈ x then 0 else max 0 ((v i x + v i (insert a x))/2)

theorem hit_nn (v : Scores V) (i a : V) (x : Finset V) : 0 ≤ hit v i a x := by
  unfold hit
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem Valid.hit_le (h : Valid I v) (hi : i ∈ I) (a : V) (x : Finset V) :
    hit v i a x ≤ 1 := by
  unfold hit
  split
  · norm_num
  apply max_le (by norm_num)
  linarith only [(le_abs_self _).trans (h.bound i hi x),
    (le_abs_self _).trans (h.bound i hi (insert a x))]

theorem Valid.hit_zero (h : Valid I v) (hi : i ∈ I) {x : Finset V} (hx : i ∈ x) (a : V) :
    hit v i a x = 0 := by
  simp [hit,h.off i hi x hx,h.off i hi (insert a x) (mem_insert_of_mem hx)]

theorem Valid.same (h : Valid I v) (hi : i ∈ I) {a b : V} (ha : a ∈ I) (hb : b ∈ I)
    (s : SameSide i a b) {x : Finset V} (nb : b ∉ x) : hit v i a x ≤ hit v i b x := by
  by_cases na : a ∈ x
  · rw [hit,if_pos na]
    exact hit_nn _ _ _ _
  · simp only [hit,if_neg na,if_neg nb,h.swap i hi a ha b hb s x na nb,le_refl]

variable [Fintype V]

def gain (v : Scores V) (i : V) := 2 * (uniform V).E (v i)

theorem chosen (v : Scores V) (i a : V) (p : Finset V → Prop) :
    (uniform V).E (fun x => vote p a x * v i x) ≤
      2 * (uniform V).E (fun x => hit v i a x * ind (p x)) := by
  rw [Layer.fold a,← (uniform V).left]
  apply (uniform V).mono
  intro x
  by_cases ax : a ∈ x
  · simp [ax,hit]
  simp only [if_neg ax,vote,erase_insert ax,erase_eq_of_notMem ax,toggle,hit]
  by_cases e : p x
  · simp only [ind,if_pos e,one_mul,mul_one]
    linarith [le_max_right 0 ((v i x + v i (insert a x))/2)]
  · simp [ind,e]

end Soft

#print axioms Soft.Valid.same
#print axioms Soft.chosen
end Bounds86
