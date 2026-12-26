import ErdosGraph3.Cyclic
import Mathlib.Data.Finset.Card

/-!
# Witnesses for the small values k(n,3)

The non-circulant graph on 14 vertices and the circulant on 22
vertices are the constructions in Observations 4.1 and 4.2 of
Ihringer, Rajendraprasad and Weinert, arXiv:1707.09556.
On eight vertices we use the circulant with steps 1 and -2.
-/

namespace Bounds112
open Finset

theorem lower2 : 4 ≤ dirRamsey3 2 :=
  cyclic_lower (n := 3) (d := 2) (b := 0) (k := 1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lower3 : 9 ≤ dirRamsey3 3 :=
  cyclic_lower (n := 8) (d := 66) (b := 56) (k := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

namespace Fourteen

def arc (x y : ℕ) : Bool := (x+1)%14 == y || (x+12)%14 == y ||
  (x+(if x%2 == 0 then 4 else 8))%14 == y

def joined (x y : ℕ) := x == y || arc x y || arc y x

theorem no_trans : (allLess 14 fun x => allLess 14 fun y =>
    !arc x y || allLess 14 fun z => !arc y z || !arc x z) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem no_four : (allLess 14 fun x => allLess 14 fun y =>
    joined x y || allLess 14 fun z => (joined x z || joined y z) ||
      allLess 14 fun w => joined x w || joined y w || joined z w) = true := by
  decide +kernel

def G {N : ℕ} (x y : Fin N) : Prop := arc x.val y.val = true

theorem avoid {N : ℕ} (hn : N ≤ 14) : ¬ Triangle (@G N) := by
  rintro ⟨x,y,z,_,_,_,a,b,c⟩
  unfold G at a b c
  have r := less_sound (less_sound no_trans (x.isLt.trans_le hn)) (y.isLt.trans_le hn)
  simp only [a,Bool.not_true,Bool.false_or] at r
  have t := less_sound r (z.isLt.trans_le hn)
  simp [b,c] at t

theorem cap {N : ℕ} (hn : N ≤ 14) (s : Finset (Fin N)) (ind : Independent G s) :
    #s ≤ 3 := by
  have pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → joined x.val y.val = false := by
    intro x hx y hy ne
    have a := ind x hx y hy ne
    have b := ind y hy x hx ne.symm
    have z : x.val ≠ y.val := fun e => ne (Fin.ext e)
    unfold G at a b
    simp [joined,z,a,b]
  by_contra! gt
  obtain ⟨x,hx,y,hy,z,hz,w,hw,xy,xz,xw,yz,yw,zw⟩ := three_lt_card.mp gt
  have a := less_sound (less_sound no_four (x.isLt.trans_le hn)) (y.isLt.trans_le hn)
  rw [pair x hx y hy xy,Bool.false_or] at a
  have b := less_sound a (z.isLt.trans_le hn)
  simp only [pair x hx z hz xz,pair y hy z hz yz,Bool.false_or] at b
  have c := less_sound b (w.isLt.trans_le hn)
  simp [pair x hx w hw xw,pair y hy w hw yw,pair z hz w hw zw] at c

end Fourteen

theorem lower4 : 15 ≤ dirRamsey3 4 := by
  by_contra! gt
  have hn : dirRamsey3 4 ≤ 14 := by omega
  rcases threshold 4 Fourteen.G with ⟨s,sz,ind⟩ | t
  · exact (Nat.not_lt_of_ge (Fourteen.cap hn s ind)) sz
  · exact Fourteen.avoid hn t

theorem lower5 : 23 ≤ dirRamsey3 5 :=
  cyclic_lower (n := 22) (d := 132114) (b := 1698764) (k := 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms lower2
#print axioms lower3
#print axioms lower4
#print axioms lower5
end Bounds112
