import ErdosGraph3.ParityCoverLift
import ErdosGraph3.ParityMaximum

/-!
# Iterating a lift with overlapping groups

The saving at each lift is the number of distinct marked vertices
minus the number of zones (including the central one).
-/

namespace Bounds1013.Parity
open Bounds1011

namespace Cover
variable {I V : Type} (L : Cover I V) [Fintype V] [Fintype I]

def marked : ℕ := ∑ v, if L.plain v then 0 else 1

omit [Fintype I] in
theorem split_order : Fintype.card L.Plain + L.marked = Fintype.card V := by
  have hu : (∑ v, if L.plain v then 1 else (0 : ℕ)) = Fintype.card L.Plain := by
    rw [Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]
  rw [← hu,marked,← Finset.sum_add_distrib]
  simpa using (show (∑ v : V, ((if L.plain v then 1 else (0 : ℕ)) +
      (if L.plain v then 0 else 1))) = ∑ _ : V, 1 from
    Finset.sum_congr rfl (by intro v _; split <;> rfl))

theorem order :
    Fintype.card L.Nodes + L.marked = 2*Fintype.card V + Fintype.card I := by
  rw [Fintype.card_sum,Fintype.card_sum]
  have h := L.split_order
  omega

theorem invariant : L.lift.marked = L.marked := by
  rw [marked, Fintype.sum_sum_type,Fintype.sum_sum_type]
  change L.marked + ((∑ _ : L.Plain, (0 : ℕ)) + ∑ _ : I, (0 : ℕ)) = _
  simp

end Cover

def Covered (k n s : ℕ) : Prop :=
  ∃ (I V : Type) (_ : Fintype V) (_ : Fintype I)
    (L : Cover I V), Fintype.card V = n ∧
    L.marked = Fintype.card I+s ∧ Tri L.G ∧ Height L.face (k+1) ∧
      ∃ c : V → Fin (k+1), Proper L.G c

variable {k n s : ℕ}

theorem Covered.realize (h : Covered k n s) : Realized k n := by
  obtain ⟨I,V,ft,fi,L,hn,_,ht,hh,hp⟩ := h
  exact ⟨V,ft,L.G,hn,ht,L.needs hh,hp⟩

theorem Covered.up (h : Covered k n s) : Covered (k+1) (2*n-s) s := by
  obtain ⟨I,V,ft,fi,L,hn,hs,ht,hh,c,hp⟩ := h
  refine ⟨I,L.Nodes,inferInstance,fi,L.lift,?_,L.invariant.trans hs,L.free ht,L.height hh,
    L.coloured hp⟩
  have hd := L.order
  omega

theorem Covered.iterate {v : ℕ} (h : Covered k (v+s) s) (t : ℕ) :
    Covered (k+t) (v*2^t+s) s := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ,← mul_assoc]
    convert ih.up using 1 <;> omega

#print axioms Covered.iterate
#print axioms Covered.realize
end Bounds1013.Parity
