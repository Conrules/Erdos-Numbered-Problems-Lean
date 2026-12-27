import ErdosGraph3.ParityCovered
import ErdosGraph3.TriangleSeed

/-!
# Edge counts for a cover lift

Each old edge remains. A plain vertex contributes a copy of its
neighbourhood. Every zone contributes exactly its own size in
edges to its tip, one for each member, plain or marked.
-/

namespace Bounds1013.Parity.Cover
open Bounds1011 Finset
variable {I V : Type} (L : Cover I V)

instance liftedDec [DecidableRel L.G.Adj] [∀ i, DecidablePred (L.zone i)] :
    DecidableRel L.lift.G.Adj := by
  rintro (i|i|i) (j|j|j) <;> simp only [lift,graph,link] <;> infer_instance

instance liftedZoneDec [∀ i, DecidablePred (L.zone i)] [DecidableRel L.apart] (i : I) :
    DecidablePred (L.lift.zone i) := by
  rintro (j|j|j) <;> simp only [lift,region] <;> infer_instance

instance liftedApartDec [DecidableRel L.apart] : DecidableRel L.lift.apart :=
  inferInstanceAs (DecidableRel L.apart)

variable [Fintype V] [Fintype I]

omit [Fintype I] in
theorem separate (f : V → ℕ) :
    (∑ x : L.Plain, f x.val) + (∑ x, if L.plain x = false then f x else 0) = ∑ x, f x := by
  have hp : ∀ x : L.Plain, L.plain x.val = true := fun x => x.property
  have hn : ∀ x : {v // ¬ L.plain v = true}, L.plain x.val = false :=
    fun x => Bool.eq_false_of_not_eq_true x.property
  have h := Fintype.sum_subtype_add_sum_subtype (fun x => L.plain x = true)
    (fun x => if L.plain x = false then f x else 0)
  have ht : (∑ x : {v // ¬ L.plain v = true}, f x.val) =
      (∑ x, if L.plain x = false then f x else 0) := by simpa [hp,hn] using h
  rw [← ht]
  exact Fintype.sum_subtype_add_sum_subtype (fun x => L.plain x = true) f

variable [DecidableRel L.G.Adj] [∀ i, DecidablePred (L.zone i)]

def degree (x : V) : ℕ := ∑ y, if L.G.Adj x y then 1 else 0

def inc : ℕ := ∑ x, if L.plain x = false then L.degree x else 0

def internal : ℕ := ∑ x, if L.plain x = false then
  (∑ y, if L.plain y = false then (if L.G.Adj x y then 1 else 0) else 0) else 0

def volume : ℕ := ∑ i, size (L.zone i)

def memberships : ℕ := ∑ i, ∑ x,
  if L.plain x = false then (if L.zone i x then 1 else 0) else 0

def pairs [DecidableRel L.apart] : ℕ := ∑ i, ∑ j, if L.apart i j then 1 else 0

omit [Fintype I] [∀ i, DecidablePred (L.zone i)] in
theorem outside :
    (∑ x : L.Plain, L.degree x.val) + L.inc = darts L.G :=
  L.separate L.degree

omit [Fintype I] [∀ i, DecidablePred (L.zone i)] in
theorem reverse :
    (∑ x, ∑ y : L.Plain, if L.G.Adj x y.val then 1 else (0 : ℕ)) =
      ∑ y : L.Plain, L.degree y.val := by
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp [SimpleGraph.adj_comm (G := L.G) (u := x) (v := y.val)]

omit [DecidableRel L.G.Adj] in
theorem tips :
    (∑ i, ∑ x : L.Plain, if L.zone i x.val then 1 else (0 : ℕ)) + L.memberships =
      L.volume := by
  rw [memberships,volume,← sum_add_distrib]
  exact sum_congr rfl fun i _ => L.separate (fun x => if L.zone i x then 1 else 0)

omit [DecidableRel L.G.Adj] in
theorem hits :
    (∑ i, ∑ x, if L.plain x = false ∧ L.zone i x then 1 else (0 : ℕ)) =
      L.memberships := by
  simp only [memberships,ite_and]

theorem count :
    darts L.lift.G + 2*L.inc = 3*darts L.G + 2*L.volume := by
  have hc := L.reverse
  have hd := L.outside
  have hv := L.tips
  have hh := L.hits
  simp [darts,Fintype.sum_sum_type,lift,graph,link,sum_add_distrib]
  have hv' := L.tips
  have hh' := L.hits
  rw [sum_comm] at hv' hh'
  simp [degree,darts] at hc hd hv hh hv' hh'
  omega

#print axioms count
end Bounds1013.Parity.Cover
