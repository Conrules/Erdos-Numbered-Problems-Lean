import ErdosGraph3.JoinThetaLink
import ErdosGraph3.JoinThetaCut

/-!
# The two contributions at an oriented edge

Delete the opposite anchors. Separate the remaining first
part into vertices outside the second part and vertices in
the intersection. Keep the whole second part in each count.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

lemma erase_cost (G : SimpleGraph V) (U W : Finset V) (x y : V) :
    #(box G U W) ≤ #(box G (U.erase y) (W.erase x)) + (#U+#W) := by
  have sub : box G U W ⊆ box G (U.erase y) (W.erase x) ∪
      ((U ×ˢ ({x} : Finset V)) ∪ (({y} : Finset V) ×ˢ W)) := by
    intro p h
    simp only [mem_box,mem_union,mem_erase,mem_product,mem_singleton] at h ⊢
    grind
  exact ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add le_rfl ((card_union_le ..).trans_eq (by simp)))

lemma split_rows (G : SimpleGraph V) (U W : Finset V) :
    #(box G U W) ≤ #(box G (U \ W) W) + #(box G (U ∩ W) W) := by
  have sub : box G U W ⊆ box G (U \ W) W ∪ box G (U ∩ W) W := by
    intro p h
    simp only [mem_box,mem_union,mem_sdiff,mem_inter] at h ⊢
    tauto
  exact (card_le_card sub).trans (card_union_le ..)

variable [Fintype V]

def charge (G : SimpleGraph V) (x y : V) := #(box G (ns G x) (ns G y))

def aside (G : SimpleGraph V) (x y : V) := (ns G x).erase y

def outer (G : SimpleGraph V) (x y : V) := aside G x y \ aside G y x

def shared (G : SimpleGraph V) (x y : V) := aside G x y ∩ aside G y x

def main (G : SimpleGraph V) (t k : ℕ) (x y : V) :=
  #(box G (outer G x y) (aside G y x)) - fee t k * (D G x + D G y)

def rest (G : SimpleGraph V) (t k : ℕ) (x y : V) :=
  #(box G (shared G x y) (aside G y x)) - 4 * fee t k * (D G x + D G y)

lemma charge_parts (G : SimpleGraph V) (t k : ℕ) (x y : V) :
    charge G x y ≤ main G t k x y + rest G t k x y +
      (1+5*fee t k)*(D G x + D G y) := by
  have e := erase_cost G (ns G x) (ns G y) x y
  have w := split_rows G ((ns G x).erase y) ((ns G y).erase x)
  unfold charge main rest outer shared aside D
  rw [add_mul,one_mul,mul_assoc 5,mul_assoc 4]
  omega

#print axioms erase_cost
#print axioms split_rows
#print axioms charge_parts
end Bounds766.Join
