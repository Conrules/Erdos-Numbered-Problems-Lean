import ErdosGraph3.SevenBrownGraph
import Mathlib.FieldTheory.Finite.Basic

/-!
# Counting points on the nonsquare level

Choose the first coordinate nonzero and the third coordinate
arbitrarily. The second coordinate is then determined. This
gives q(q−1) possible differences from every vertex.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F : Type*} [Field F] {d t : F} {a b c x y z u v w : F × F × F}

def step (d : F) (w : Fˣ × F) : F × F × F :=
  (w.1,(d-w.2*w.2)/(w.1:F),w.2)

lemma step_eq (d : F) (w : Fˣ × F) : Q (step d w) = d := by
  simp only [step,Q]
  rw [mul_div_cancel₀ _ (Units.ne_zero _),sub_add_cancel]

lemma step_inj (d : F) : Function.Injective (step d) := by
  intro a b h
  apply Prod.ext
  · exact Units.ext (congrArg (fun x : F × F × F => x.1) h)
  exact congrArg (fun x : F × F × F => x.2.2) h

lemma steps (hd : BadSquare d) (a : F × F × F) (w : Fˣ × F) :
    (graph d).Adj a (a - step d w) := by
  have e : Q (a-(a-step d w)) = d := by rw [sub_sub_cancel,step_eq]
  refine ⟨fun h => nonzero hd ?_,e⟩
  rw [← h,sub_self] at e
  simpa [Q] using e.symm

variable [Fintype F] {p : ℕ}

lemma brown_degree (hd : BadSquare d) (a : F × F × F) :
    (Fintype.card F-1)*Fintype.card F ≤ D (graph d) a := by
  let g : Fˣ × F → F × F × F := fun w => a - step d w
  have inj : Function.Injective g := fun _ _ h => step_inj d (sub_right_inj.mp h)
  have s : univ.image g ⊆ ns (graph d) a := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact mem_ns.mpr (steps hd a w)
  have e := card_le_card s
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_units] at e

theorem brown_size (hd : BadSquare d) (q : Fintype.card F = p) :
    p^4*(p-1) ≤ 2*(graph d).edgeSet.ncard := by
  have e := sum_le_sum (s := univ) fun a _ => brown_degree hd a
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,q,total_degree] at e
  exact le_trans (le_of_eq (by ring)) e

theorem field_host (p : ℕ) [Fact p.Prime] (lp : 2 < p) :
    ∃ G : SimpleGraph (ZMod p × ZMod p × ZMod p),
      No33 G ∧ p^4*(p-1) ≤ 2*G.edgeSet.ncard := by
  have two : (2:ZMod p) ≠ 0 := by
    rw [Ne,← Nat.cast_two,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) lp
  have odd : ringChar (ZMod p) ≠ 2 := by
    intro e
    have : CharP (ZMod p) 2 := ringChar.of_eq e
    exact two (by simpa using CharP.cast_eq_zero (ZMod p) 2)
  obtain ⟨d,h⟩ := FiniteField.exists_nonsquare odd
  have bad : BadSquare d := fun z hz => h ⟨z,hz⟩
  exact ⟨graph d,brown_free two bad,brown_size bad (ZMod.card p)⟩

#print axioms brown_degree
#print axioms brown_size
#print axioms field_host
end Bounds766.Brown
