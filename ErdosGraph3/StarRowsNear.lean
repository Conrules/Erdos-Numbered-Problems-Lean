import ErdosGraph3.StarRowsAdd
import ErdosGraph3.StarRowsBand

/-!
# An exact criterion using a closed set of exceptional rows

With all nonzero columns present and r extra points in
column zero, the order is q²+r−1. Consequently the star
parameter n=q²−q+r−1 attains Parsons' upper bound whenever
the required set of r rows exists.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

lemma order (c : Covers A S) :
    #(attached A S) = #A*Fintype.card K+#S+#A := by
  have i : Function.Injective (fun y : K => ((0:K),-y)) := by
    intro a b h
    exact neg_injective (congrArg Prod.snd h)
  have j : Disjoint (A ×ˢ (univ : Finset K)) (S.image (fun y => ((0:K),-y))) := by
    apply Finset.disjoint_left.mpr
    intro y a b
    obtain ⟨z,_,rfl⟩ := mem_image.mp b
    exact c.1 (mem_product.mp a).1
  rw [attached,card_disjSum,core,card_union_of_disjoint j,card_product,card_univ,
    card_image_of_injective S i]

theorem star (h : Fintype.card K = q) (a : #A+1 = q) (s : #S = r)
    (c : Covers A S) (v : Closed S) (l : 2 ≤ q) (e : n+q+1 = q^2+r) :
    ramsey n = n+q+1 := by
  have b : r ≤ q := by rw [← s,← h]; exact card_le_univ _
  apply le_antisymm (Plane.at_most q l (by omega))
  have u : Fintype.card ↥(attached A S) = n+q := by
    rw [Fintype.card_coe,order c,h,s]
    nlinarith [congrArg (fun x => x*q) a]
  exact ramsey_lower u (Plane.thin_restrict _) (fun x => a ▸ raised c v x)

theorem binary_bottom (i : k ≠ 0) (u : q = 2^k) (e : n+q+1 = q^2) :
    ramsey n = n+q+1 := by
  obtain ⟨F,I,J,w,t⟩ := binary_field i u
  let B := (univ : Finset F).erase 0
  have h : #B+1 = q := (card_erase_add_one (mem_univ _)).trans (card_univ.trans w)
  exact star (S := ∅) w h rfl (zero_of_char t (notMem_erase _ _))
    (by simp [Closed]) (binary_power i u).two_le (by simpa)
#print axioms order
#print axioms star
#print axioms binary_bottom
end Bounds552.Rows
