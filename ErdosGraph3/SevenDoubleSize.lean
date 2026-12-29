import ErdosGraph3.SevenDoubleField
import ErdosGraph3.SevenRowsTransfer
import Mathlib.Algebra.CharP.Two

/-!
# Finite lower estimates for the punctured cube

For arbitrary host orders use a rectangular set of field points.
At exactly 2q² vertices in characteristic two, use all columns.
Only the two copies of the q points with first coordinate zero
can lose a neighbour on discarding the loops.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] {n r q : ℕ}

theorem corner_rect (u : Fin r ↪ F) (h : 2*(Fintype.card F*r) ≤ n) :
    Fintype.card F*r*(2*r-1) ≤ extremalNumber n corner := by
  have t := corner_lower (twins_free u) (n := n)
    (by simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        rwa [mul_comm _ 2,mul_comm r])
  have e := twins_size u
  rw [Fintype.card_fin] at e
  exact e.trans t

theorem corner_rect_prime (p : q.Prime) (cq : 2*r < q) (v : q*r ≤ n/4) :
    8*FieldGraph.value q r ≤ extremalNumber n corner := by
  let _ : Fact q.Prime := ⟨p⟩
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2*r)) ≤ Fintype.card (ZMod q) by
      rw [Fintype.card_fin,ZMod.card]; omega)
  have b := corner_rect u (n := n) (by
    rw [ZMod.card,show 2*(q*(2*r)) = 4*(q*r) by ring]
    omega)
  rw [ZMod.card] at b
  refine le_trans ?_ b
  have a : 4*(q*r*(2*r-1)) ≤ q*(2*r)*(2*(2*r)-1) := by
    rw [show 4*(q*r*(2*r-1)) = q*(2*r)*(2*(2*r-1)) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold FieldGraph.value
  omega

theorem corner_power [CharP F 2] (hq : Fintype.card F = q) :
    2*q^3 ≤ extremalNumber (2*q^2) corner + q := by
  let u := Function.Embedding.refl F
  let S := univ.image (fun z : F × Bool => (((0:F),z.1),z.2))
  have b : #S ≤ q*2 := card_image_le.trans_eq (by
    rw [card_univ,Fintype.card_prod,Fintype.card_bool,hq])
  have s (x : (F × F) × Bool) (w : F × Bool) :
      (twins u).Adj x (twinHit u x w) ∨ (x ∈ S ∧ twinHit u x w = x) := by
    by_cases h : twinHit u x w = x
    · have t : x.1.2 + (twinHit u x w).1.2 = x.1.1 * (twinHit u x w).1.1 := by
        simp [twinHit,u,add_sub_cancel]
      rw [h,CharTwo.add_self_eq_zero] at t
      have e : x.1.1 = 0 := by simpa using (mul_eq_zero.mp t.symm)
      exact Or.inr ⟨mem_image.mpr ⟨(x.1.2,x.2),mem_univ _,by simp [Prod.ext_iff,e]⟩,h⟩
    exact Or.inl (twin_adj u x w h)
  have t := supply S (twinHit u) (twinHit_inj u) s
  simp only [Fintype.card_prod,Fintype.card_bool,hq] at t
  have f := corner_lower (twins_free u) (n := 2*q^2)
    (by rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hq,mul_comm _ 2,sq])
  linarith only [b,t,f]

#print axioms corner_rect_prime
#print axioms corner_power
end Bounds766.Seven
