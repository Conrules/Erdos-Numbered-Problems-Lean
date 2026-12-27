import ErdosGraph3.ParitySimultaneous
import ErdosGraph3.TriangleMinimum
import Mathlib.Data.Fintype.Option

/-!
# Order and chromatic number after repeated simultaneous lifts

If m vertices are marked and there are r labels, the new order is
2n − m + r + 1. The same m and r can be used at every step.
The proof retains an explicit upper colouring as well.
-/

namespace Bounds1013.Parity
open Bounds1011

namespace Pattern
variable {I V : Type} {k : ℕ} (L : Pattern I V)

theorem coloured {c : V → Fin k} (h : Proper L.G c) :
    ∃ d : L.Nodes → Fin (k+1), Proper L.lift.G d := by
  let d : L.Nodes → Fin (k+1) := Sum.elim (fun i => (c i).succ)
    (Sum.elim (fun i => (c i.val).succ) (fun _ => 0))
  refine ⟨d,?_⟩
  rintro (i|i|p) (j|j|q) <;> simp [d,lift,graph,link] <;>
    first | exact fun e => h e | exact fun _ => (Fin.succ_ne_zero _).symm

variable [Fintype V] [Fintype I]

def marked : ℕ := ∑ v, if L.mark v = none then 0 else 1

omit [Fintype I] in
theorem split_order : Fintype.card L.Plain + L.marked = Fintype.card V := by
  have hu : (∑ v, if L.mark v = none then 1 else (0 : ℕ)) = Fintype.card L.Plain := by
    rw [Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]
  rw [← hu,marked,← Finset.sum_add_distrib]
  simpa using (show (∑ v : V, ((if L.mark v = none then 1 else (0 : ℕ)) +
      (if L.mark v = none then 0 else 1))) = ∑ _ : V, 1 from
    Finset.sum_congr rfl (by intro v _; split <;> rfl))

theorem order :
    Fintype.card L.Nodes + L.marked = 2*Fintype.card V + Fintype.card I + 1 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_option]
  have h := L.split_order
  omega

theorem invariant : L.lift.marked = L.marked := by
  rw [marked, Fintype.sum_sum_type,Fintype.sum_sum_type]
  change L.marked + ((∑ _ : L.Plain, (0 : ℕ)) + ∑ _ : Option I, (0 : ℕ)) = _
  simp

end Pattern

def Marked (k n s : ℕ) : Prop :=
  ∃ (I V : Type) (_ : Fintype V) (_ : Fintype I)
    (L : Pattern I V), Fintype.card V = n ∧
    L.marked = Fintype.card I+1+s ∧ Tri L.G ∧ Height L.face (k+1) ∧
      ∃ c : V → Fin (k+1), Proper L.G c

variable {k n s : ℕ}

theorem Marked.realize (h : Marked k n s) : Realized k n := by
  obtain ⟨I,V,ft,fi,L,hn,_,ht,hh,hp⟩ := h
  exact ⟨V,ft,L.G,hn,ht,L.needs hh,hp⟩

theorem Marked.up (h : Marked k n s) : Marked (k+1) (2*n-s) s := by
  obtain ⟨I,V,ft,fi,L,hn,hs,ht,hh,c,hp⟩ := h
  refine ⟨I,L.Nodes,inferInstance,fi,L.lift,?_,L.invariant.trans hs,L.free ht,L.height hh,
    L.coloured hp⟩
  have hd := L.order
  omega

theorem Marked.iterate {v : ℕ} (h : Marked k (v+s) s) (t : ℕ) :
    Marked (k+t) (v*2^t+s) s := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ,← mul_assoc]
    convert ih.up using 1 <;> omega

#print axioms Marked.iterate
#print axioms Marked.realize
end Bounds1013.Parity
