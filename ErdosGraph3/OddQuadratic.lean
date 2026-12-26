import ErdosGraph3.OddSmall
import ErdosGraph3.OddFrame
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Erdős–Graham, problem 609. A 64 k² upper bound

For k positive, a k-colouring of the pairs on 2^k+1 vertices
contains a monochromatic odd cycle of length strictly below 64 k².
The result applies also to covers by k possibly overlapping graphs.

The dimension obstruction and the Clifford construction build on
Cinna Davis and contributors, whose Lean result gives 16384 k².
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
The modules using their code retain the original MIT notice.
Here we replace the dyadic weights by reciprocal uniform sampling,
discount large coordinates in the exponential moment, sample both
parities together, and allow total cost 1/6 in the frame estimate.
This is an upper estimate. The order of growth remains open.

Problem and reference formal statement
https://www.erdosproblems.com/609
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/609.lean
-/

namespace Bounds609
open SimpleGraph
variable {V : Type*} [Fintype V] {k : ℕ}

/-- Cover form, with strict inequality by parity. -/
theorem cover_short (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V) (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length < 64*k^2 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  have h : ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ 64*k^2 := by
    by_cases hs : k < 14
    · exact short_small hk hs hV G cover
    have h0 := le_of_not_gt hs
    obtain ⟨hp,hp1⟩ := decay_range h0
    rw [show 64*k^2 = 2*(32*k^2) by omega]
    apply beyond_binary h0 hV G cover hp hp1 _ (decay_beta h0).2
    rw [show 2*(32*k^2) = 64*k^2 by omega]
    exact parity_fit h0 hV rfl
  obtain ⟨i,v,c,hc,ho,hl⟩ := h
  refine ⟨i,v,c,hc,ho,?_⟩
  obtain ⟨m,hm⟩ := ho
  omega

/-- The complete graph with each edge carrying one of k labels. -/
theorem monochromatic_short (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (C : TopEdgeLabeling V (Fin k)) :
    ∃ i v, ∃ c : (C.labelGraph i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length < 64*k^2 := by
  apply cover_short hk hV (fun i => C.labelGraph i)
  exact fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩

/-- Pair-colouring version, with the values on the diagonal ignored. -/
def colourPart (c : Sym2 V → Fin k) (i : Fin k) : SimpleGraph V :=
  SimpleGraph.fromRel (fun x y => c s(x,y) = i)

def guarantees (k m : ℕ) : Prop :=
  ∀ c : Sym2 (Fin (2^k+1)) → Fin k, ∃ i v, ∃ w : (colourPart c i).Walk v v,
    w.IsCycle ∧ Odd w.length ∧ w.length ≤ m

/-- The least length guaranteed in the question. -/
noncomputable def f (k : ℕ) : ℕ := sInf {m | guarantees k m}

theorem guarantees_short (hk : 1 ≤ k) : guarantees k (64*k^2-1) := by
  intro c
  have hV : Fintype.card (Fin (2^k+1)) = 2^k+1 := Fintype.card_fin _
  have cover (x y) (h : x ≠ y) : ∃ i, (colourPart c i).Adj x y :=
    ⟨c s(x,y),h,Or.inl rfl⟩
  obtain ⟨i,v,w,hc,ho,hl⟩ := cover_short hk hV (colourPart c) cover
  exact ⟨i,v,w,hc,ho,by omega⟩

theorem erdos609_upper (hk : 1 ≤ k) : f k ≤ 64*k^2-1 :=
  Nat.sInf_le (s := {m | guarantees k m}) (guarantees_short hk)

#print axioms cover_short
#print axioms monochromatic_short
#print axioms erdos609_upper
end Bounds609
