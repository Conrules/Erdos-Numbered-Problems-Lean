import ErdosGraph3.JoinThetaDecompose

/-!
# Cubic bounds for both portions of a link

The main term is governed by the product of both endpoint
degrees. The remaining term uses the codegree times just
one endpoint degree.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

lemma aside_sub (G : SimpleGraph V) (x y : V) : aside G x y ⊆ ns G x :=
  erase_subset ..

lemma shared_sub (G : SimpleGraph V) (x y : V) : shared G x y ⊆ joint G x y :=
  inter_subset_inter (aside_sub ..) (aside_sub ..)

theorem main_cube (e : G.Adj x y) (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    (main G t k x y)^3 ≤ (t-1)*t*(D G x)^2*(D G y)^2 := by
  have a : outer G x y ⊆ aside G x y := sdiff_subset
  have b : Disjoint (outer G x y) (aside G y x) := sdiff_disjoint
  have u : #(outer G x y) ≤ D G x := card_le_card (a.trans (aside_sub ..))
  have v : #(aside G y x) ≤ D G y := card_le_card (aside_sub ..)
  have h := link_cubic e ht free a (show aside G y x ⊆ _ from Subset.rfl) b
  apply le_trans _ (h.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)) (Nat.pow_le_pow_left v _)))
  apply Nat.pow_le_pow_left
  have q := Nat.mul_le_mul_left (fee t k) (Nat.add_le_add u v)
  unfold main
  omega

theorem rest_cube (e : G.Adj x y) (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    (rest G t k x y)^3 ≤ 64*((t-1)*t)*#(joint G x y)^2*(D G y)^2 := by
  obtain ⟨A,a,B,b,d,w⟩ := split_box G (shared G x y) (aside G y x)
  have f : A ⊆ aside G x y := a.trans inter_subset_left
  have u : #A ≤ D G x := card_le_card (f.trans (aside_sub ..))
  have v : #B ≤ D G y := card_le_card (b.trans (aside_sub ..))
  have j := card_le_card (a.trans (shared_sub ..))
  have l : rest G t k x y ≤ 4*(#(box G A B) - fee t k*(#A+#B)) := by
    have z := Nat.mul_le_mul_left (fee t k) (Nat.add_le_add u v)
    rw [rest,mul_assoc]
    omega
  have g := (link_cubic e ht free f b d).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j _)) (Nat.pow_le_pow_left v _))
  apply (Nat.pow_le_pow_left l 3).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ g).trans_eq (by ring)

#print axioms main_cube
#print axioms rest_cube
end Bounds766.Join
