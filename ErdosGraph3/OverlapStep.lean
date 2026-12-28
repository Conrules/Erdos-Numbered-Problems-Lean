import ErdosGraph3.OverlapAdvance

/-!
# A choice protecting all deferred vertices

A site's positive probability guarantees that it was unused. The sum
of tests also has a good outcome on this support, so all properties can
be maintained at once.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Ledger.next (s : Ledger H G B n D J M a t T (insert x R) f w)
    (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (hx : x ∉ T) (nx : x ∉ R) (sz : #T ≤ t) (lo : ∀ v ∈ insert x R, deg H T v ≤ d)
    (cap : visits H T x ≤ K) :
    ∃ f' w', Ledger H G B n D J M a t (insert x T) R f' w' := by
  have here : x ∈ insert x R := mem_insert_self ..
  obtain ⟨P,light,part,point⟩ := sample_mass host (s.bound host q here (lo x here))
    (s.bal host q here (lo x here)) (T.image f) (s.kept host q sz here (lo x here) cap)
  let bill (z : V) (y : W) :=
    invoice H G B n D J M a (insert x T) R (Function.update f x z) (updateRows P H G w x z) y
  have bound : P.avg (fun z => ∑ y ∈ R, bill z y) ≤ budget n t := by
    rw [P.swap R bill]
    refine le_trans (b := ∑ y ∈ R, invoice H G B n D J M a T (insert x R) f w y) ?_ ?_
    · exact sum_le_sum fun _ hy => s.advance host q hx nx lo light point hy
    · have h := s.total
      rw [sum_insert nx] at h
      exact (le_add_of_nonneg_left invoice_nonneg).trans h
  obtain ⟨z,hz,pos,total⟩ := P.select bound
  obtain ⟨fresh,p⟩ := part z hz pos
  refine ⟨Function.update f x z,updateRows P H G w x z,?_,?_,total⟩
  · exact s.placed.more hx hz fresh ((s.live x here).valid z hz p)
  · intro y hy
    exact (s.live y (mem_insert_of_mem hy)).advance hx light (light.safe host q.single) z

#print axioms Ledger.next
end Bounds567.Packing
