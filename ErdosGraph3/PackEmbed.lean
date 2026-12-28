import ErdosGraph3.PackStep
import ErdosGraph3.SizeCore

/-!
# A packing theorem for a degenerate target in a sparse complement

The order is arbitrary subject to the degeneracy condition. The induction
on T keeps R as the set of vertices still deferred. Each deferred vertex
has at most d neighbours in T. No bound on its future degree is required.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

theorem build (host : Host G B n D J) (q : Room n D J M a d t)
    (low : Degenerate H T d) (sz : #T + #R ≤ t) (dis : Disjoint T R)
    (later : ∀ y ∈ R, deg H T y ≤ d) :
    ∃ f w, State H G B n D J M a t T R f w := by
  induction T using Finset.strongInductionOn generalizing R with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have e : (0:ℝ) < #B := by rw [host.size]; exact host.pos
      have p : 0 < #B := by exact_mod_cast e
      obtain ⟨z,_⟩ := card_pos.mp p
      exact ⟨_,_,State.start H host q (fun _ => z) (by simpa using sz)⟩
    obtain ⟨x,hx,lo⟩ := low T Subset.rfl ne
    have out : x ∉ R := Finset.disjoint_left.mp dis hx
    have ds : Disjoint (T.erase x) (insert x R) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      rcases mem_insert.mp hy' with h | h
      · exact (mem_erase.mp hy).1 h
      · exact Finset.disjoint_left.mp dis (mem_erase.mp hy).2 h
    have cap : ∀ y ∈ insert x R, deg H (T.erase x) y ≤ d := by
      intro y hy
      refine (deg_mono H (erase_subset _ _) y).trans ?_
      rcases mem_insert.mp hy with rfl | sy
      · exact lo
      · exact later _ sy
    have card : #(T.erase x) + #(insert x R) ≤ t := by
      rw [card_insert_of_notMem out]
      have e := card_erase_add_one hx
      omega
    obtain ⟨f,w,s⟩ := ih _ (erase_ssubset hx) (low.restrict (erase_subset _ _)) card ds cap
    have final := s.next host q (notMem_erase _ _) out (by omega) cap
    rwa [insert_erase hx] at final

theorem pack (host : Host G B n D J) (q : Room n D J M a d t)
    (low : Degenerate H T d) (sz : #T ≤ t) : Fits H G T B := by
  obtain ⟨f,_,s⟩ := build (R := ∅) host q low (by simpa using sz) (by simp) (by simp)
  exact ⟨f,s.placed.inj,s.placed.inside,s.placed.blue⟩

#print axioms build
#print axioms pack
end Bounds567.Packing
