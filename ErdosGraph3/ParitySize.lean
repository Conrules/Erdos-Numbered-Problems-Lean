import ErdosGraph3.ParityLift
import ErdosGraph3.TriangleMinimum

/-!
# Iterating the construction

There is only one copy of every vertex of S and there are
two new tips. Both tips can be given a fresh colour.
-/

namespace Bounds1013.Parity
open Bounds1011 Zone
variable {V : Type} {k n s : ℕ}

namespace Frame
variable (L : Frame V)

theorem coloured {c : V → Fin k} (h : Proper L.G c) :
    ∃ d : L.Nodes → Fin (k+1), Proper L.lift.G d := by
  let d : L.Nodes → Fin (k+1) := Sum.elim (fun i => (c i).succ)
    (Sum.elim (fun i => (c i.val).succ) (fun _ => 0))
  refine ⟨d,?_⟩
  rintro (i|i|p) (j|j|q) <;> simp [d,lift,graph,link] <;>
    first | exact fun e => h e | exact (Fin.succ_ne_zero _).symm |
      exact fun _ => (Fin.succ_ne_zero _).symm | exact fun _ _ => (Fin.succ_ne_zero _).symm

variable [Fintype V]

def pop (z : Zone) : ℕ := ∑ v, if L.tag v = z then 1 else 0

theorem pop_eq (z : Zone) : L.pop z = Fintype.card {v // L.tag v = z} := by
  rw [pop,Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem out_card : Fintype.card L.Out + L.pop S = Fintype.card V := by
  rw [pop_eq]
  have h := Fintype.card_congr (Equiv.sumCompl (fun v => L.tag v = S))
  rw [Fintype.card_sum] at h
  exact (Nat.add_comm _ _).trans h

theorem order : Fintype.card L.Nodes + L.pop S = 2*Fintype.card V + 2 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool]
  have h := L.out_card
  omega

theorem invariant : L.lift.pop S = L.pop S := by
  have h : ∀ i : L.Out, L.tag i.val ≠ S := fun i => i.property
  rw [pop, Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  change L.pop S + ((∑ i : L.Out, if L.tag i.val = S then 1 else (0 : ℕ)) + (0+0)) = _
  simp [h]

theorem popB : L.lift.pop B = 2*L.pop B + 1 := by
  have h : ∀ i : {v // L.tag v = S}, L.tag i.val ≠ B := by
    intro i
    rw [i.property]
    decide
  have he := Fintype.sum_subtype_add_sum_subtype (fun v => L.tag v = S)
    (fun v => if L.tag v = B then 1 else (0 : ℕ))
  have eq : (∑ i : L.Out, if L.tag i.val = B then 1 else (0 : ℕ)) = L.pop B := by
    simpa [h,pop] using he
  rw [pop, Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  change L.pop B + ((∑ i : L.Out, if L.tag i.val = B then 1 else (0 : ℕ)) + (0+1)) = _
  rw [eq]
  omega

end Frame

def Witness (k n s : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (L : Frame V), Fintype.card V = n ∧
    L.pop S = s ∧ Tri L.G ∧ Height L.face (k+1) ∧ ∃ c : V → Fin (k+1), Proper L.G c

theorem Witness.realize (h : Witness k n s) : Realized k n := by
  obtain ⟨V,ft,L,hn,_,ht,hh,hp⟩ := h
  exact ⟨V,ft,L.G,hn,ht,L.needs hh,hp⟩

theorem Witness.up (h : Witness k n s) : Witness (k+1) (2*n+2-s) s := by
  obtain ⟨V,ft,L,hn,hs,ht,hh,c,hp⟩ := h
  refine ⟨L.Nodes,inferInstance,L.lift,?_,L.invariant.trans hs,L.free ht,L.height hh,L.coloured hp⟩
  have hd := L.order
  omega

theorem Witness.iterate {v : ℕ} (h : Witness k (v+s-2) s) (hs : 2 ≤ s) (t : ℕ) :
    Witness (k+t) (v*2^t+s-2) s := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ,← mul_assoc]
    convert ih.up using 1 <;> omega

#print axioms Witness.iterate
#print axioms Witness.realize
end Bounds1013.Parity
