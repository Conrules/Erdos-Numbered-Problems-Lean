import ErdosGraph3.ParitySize
import ErdosGraph3.TriangleSeed

/-!
# Counting edges in a restricted lift

The correction to three times the old edge count depends only on
the order, the number of B vertices, and the sum of degrees in S.
-/

namespace Bounds1013.Parity.Frame
open Bounds1011 Zone Finset
variable {V : Type} (L : Frame V)

instance liftDec [DecidableRel L.G.Adj] : DecidableRel L.lift.G.Adj := by
  rintro (i|i|i) (j|j|j) <;> simp only [lift,graph,link] <;> infer_instance

variable [Fintype V] [DecidableRel L.G.Adj]

def valence (i : V) : ℕ := ∑ j, if L.G.Adj i j then 1 else 0
def inc : ℕ := ∑ i, if L.tag i = S then L.valence i else 0
def outside : ℕ := ∑ i : L.Out, L.valence i.val

theorem part : L.inc + L.outside = darts L.G := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => L.tag i = S)
    (fun i => if L.tag i = S then L.valence i else 0)
  have hs : ∀ i : {v // L.tag v = S}, L.tag i.val = S := fun i => i.property
  have ho : ∀ i : L.Out, L.tag i.val ≠ S := fun i => i.property
  have hu : (∑ i : {v // L.tag v = S}, L.valence i.val) = L.inc := by
    simpa [inc,hs,ho] using he
  rw [← hu]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => L.tag i = S) L.valence

theorem restricted (i : V) (hi : L.tag i = S) :
    (∑ j : L.Out, if L.G.Adj i j.val then 1 else (0 : ℕ)) = L.valence i := by
  have h : ∀ j : {v // L.tag v = S}, ¬ L.G.Adj i j.val := by
    intro j he
    have hm := L.touches he hi
    rw [j.property] at hm
    contradiction
  simpa [h,valence] using Fintype.sum_subtype_add_sum_subtype (fun j => L.tag j = S)
    (fun j => if L.G.Adj i j then 1 else (0 : ℕ))

theorem inc_step : L.lift.inc = 2*L.inc + L.pop S := by
  have ho : ∀ i : L.Out, L.tag i.val ≠ S := fun i => i.property
  have vs (i : V) (hi : L.tag i = S) :
      L.lift.valence (L.old i) = 2*L.valence i+1 := by
    rw [valence,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
    change L.valence i + ((∑ j : L.Out, if L.G.Adj i j.val then 1 else (0 : ℕ)) +
      ((if true = true ∧ L.tag i = S then 1 else 0) +
       (if false = true ∧ L.tag i = S then 1 else 0))) = _
    rw [L.restricted _ hi]
    simp [hi,two_mul,add_assoc]
  rw [inc,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [show ∀ i : V, L.lift.tag (.inl i) = L.tag i from fun _ => rfl,
    show ∀ j : L.Out, L.lift.tag (.inr (.inl j)) = L.tag j.val from fun _ => rfl,
    show L.lift.tag (.inr (.inr true)) = A from rfl,
    show L.lift.tag (.inr (.inr false)) = B from rfl,
    ho, reduceCtorEq, if_false, sum_const_zero,add_zero]
  rw [inc,pop,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : L.tag i = S
  · simp [hi,show L.lift.valence (.inl i) = 2*L.valence i + 1 from vs i hi]
  · simp [hi]

theorem cross :
    (∑ i, ∑ j : L.Out, if L.G.Adj i j.val then 1 else (0 : ℕ)) = L.outside := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  simp [SimpleGraph.adj_comm (G := L.G) (u := i) (v := j.val)]

omit [DecidableRel L.G.Adj] in
theorem far :
    (∑ j : L.Out, if L.tag j.val = B then 1 else (0 : ℕ)) = L.pop B := by
  have h : ∀ i : {v // L.tag v = S}, L.tag i.val ≠ B := by
    intro i
    rw [i.property]
    decide
  simpa [h,pop] using Fintype.sum_subtype_add_sum_subtype (fun v => L.tag v = S)
    (fun v => if L.tag v = B then 1 else (0 : ℕ))

theorem count :
    darts L.lift.G + 2*L.inc = 3*darts L.G + 2*(Fintype.card V + L.pop B) := by
  have hd := L.part
  have ho := L.out_card
  have hc := L.cross
  have hb := L.far
  simp [darts,Fintype.sum_sum_type,lift,graph,link,sum_add_distrib]
  simp [pop,inc,darts,outside,valence] at hd ho hc hb
  simp [inc,pop,valence]
  omega

#print axioms inc_step
#print axioms count
end Bounds1013.Parity.Frame
