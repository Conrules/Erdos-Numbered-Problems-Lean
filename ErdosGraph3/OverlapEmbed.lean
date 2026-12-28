import ErdosGraph3.OverlapStep

/-!
# Positive-fraction packing with a two-step condition

For each nonempty subset S it suffices to find one last vertex with
small degree and few length-two walks into S minus that vertex. No
restriction on walks through later neighbours is needed. For example,
a target of degeneracy d and maximum degree L allows the choice K = dL.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a K : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y v : W} {f : W → V} {w : W → V → ℝ}

def LightOrder (H : SimpleGraph W) (T : Finset W) (d : ℕ) (K : ℝ) : Prop :=
  ∀ S ⊆ T, S.Nonempty → ∃ x ∈ S, deg H S x ≤ d ∧ visits H (S.erase x) x ≤ K

lemma FewVisits.order (cap : FewVisits H T d K) (low : Degenerate H T d) :
    LightOrder H T d K := by
  intro S sub ne
  obtain ⟨x,hx,lo⟩ := low S sub ne
  exact ⟨x,hx,lo,cap _ ((erase_subset x S).trans sub) x (sub hx)
    ((deg_mono H (erase_subset x S) x).trans lo)⟩

theorem build_ledger (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (low : LightOrder H T d K) (sz : #T + #R ≤ t) (dis : Disjoint T R)
    (later : ∀ y ∈ R, deg H T y ≤ d) :
    ∃ f w, Ledger H G B n D J M a t T R f w := by
  induction T using Finset.strongInductionOn generalizing R with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ne
    · have e : (0:ℝ) < #B := by rw [host.size]; exact host.pos
      have p : 0 < #B := by exact_mod_cast e
      obtain ⟨z,_⟩ := card_pos.mp p
      exact ⟨_,_,Ledger.start H host q (fun _ => z) (by simpa using sz)⟩
    obtain ⟨x,hx,lo,vis⟩ := low T Subset.rfl ne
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
    obtain ⟨f,w,s⟩ := ih _ (erase_ssubset hx) (fun S hS => low S (hS.trans (erase_subset _ _))) card ds cap
    have final := s.next host q (notMem_erase _ _) out (by omega) cap vis
    rwa [insert_erase hx] at final

theorem pack_linear (host : Host G B n D J) (q : Capacity n D J M a K d t)
    (low : LightOrder H T d K) (sz : #T ≤ t) : Fits H G T B := by
  obtain ⟨f,_,s⟩ := build_ledger (R := ∅) host q low (by simpa using sz) (by simp) (by simp)
  exact ⟨f,s.placed.inj,s.placed.inside,s.placed.blue⟩

theorem pack_degree (host : Host G B n D J)
    {L : ℝ} (q : Capacity n D J M a ((d:ℝ)*L) d t) (lp : 0 ≤ L)
    (low : Degenerate H T d) (cap : ∀ y ∈ T, (deg H T y:ℝ) ≤ L)
    (sz : #T ≤ t) : Fits H G T B :=
  pack_linear host q ((few_of_degree lp cap d).order low) sz

#print axioms FewVisits.order
#print axioms build_ledger
#print axioms pack_linear
#print axioms pack_degree
end Bounds567.Packing
