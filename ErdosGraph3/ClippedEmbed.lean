import ErdosGraph3.ClippedAdvance

/-!
# Packing with sparse red neighbourhoods

The target order is at most n/(4M). For an application to Erdős 567(iii)
only the high-degree core needs this restriction. The hypotheses on the
host control edges in a single red neighbourhood, with no bound on
codegrees of nonadjacent vertices.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D k M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

lemma Plan.next (s : Plan H G B n D k M a t T (insert x R) f w)
    (b : Board G B n D k) (q : Margin n D k M a d t)
    (hx : x ∉ T) (nx : x ∉ R) (sz : #T ≤ t) (lo : ∀ y ∈ insert x R, deg H T y ≤ d) :
    ∃ f' w', Plan H G B n D k M a t (insert x T) R f' w' := by
  have here : x ∈ insert x R := mem_insert_self ..
  have sx := s.sites x here
  have room := full b q sx (lo x here) (s.parts here).1
  obtain ⟨P,h,part⟩ := decide_law b q sx room (T.image f) (card_image_le.trans sz)
  let bill (z : V) (y : W) :=
    rowBill H G B n D k M a (insert x T) R (nextRows P H G M w x z) y
  have bound : P.avg (fun z => ∑ y ∈ R, bill z y) ≤ (t:ℝ)*(1+t) := by
    rw [P.swap R bill]
    refine le_trans (b := ∑ y ∈ R, rowBill H G B n D k M a T (insert x R) w y) ?_ ?_
    · exact sum_le_sum fun _ hy => s.advance b q hx nx lo h hy
    · have a := s.total
      rw [sum_insert nx] at a
      exact (le_add_of_nonneg_left nonneg).trans a
  obtain ⟨z,hz,pos,total⟩ := P.select bound
  obtain ⟨fresh,p⟩ := part z hz pos
  refine ⟨Function.update f x z,nextRows P H G M w x z,?_,?_,?_,total⟩
  · exact s.placed.more hx hz fresh (s.valid x here z hz p)
  · intro y hy
    have sy := s.sites y (mem_insert_of_mem hy)
    unfold nextRows
    split
    · exact sy.next q.cap h.safe z
    exact sy
  exact fun y hy _ hi v => s.still hx (mem_insert_of_mem hy) h z hi v

theorem build_clip (host : Board G B n D k) (q : Margin n D k M a d t)
    (low : Degenerate H T d) (sz : #T + #R ≤ t) (dis : Disjoint T R)
    (later : ∀ y ∈ R, deg H T y ≤ d) :
    ∃ f w, Plan H G B n D k M a t T R f w := by
  induction T using Finset.strongInductionOn generalizing R with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have e : (0:ℝ) < #B := by rw [host.size]; exact host.np
      have p : 0 < #B := by exact_mod_cast e
      obtain ⟨z,_⟩ := card_pos.mp p
      exact ⟨_,_,Plan.start H host q (fun _ => z) (by simpa using sz)⟩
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

theorem pack_clipped (host : Board G B n D k) (q : Margin n D k M a d t)
    (low : Degenerate H T d) (sz : #T ≤ t) : Fits H G T B := by
  obtain ⟨f,_,s⟩ := build_clip (R := ∅) host q low (by simpa using sz) (by simp) (by simp)
  exact ⟨f,s.placed.inj,s.placed.inside,s.placed.blue⟩

#print axioms Plan.next
#print axioms build_clip
#print axioms pack_clipped
end Bounds567.Packing.Clipped
