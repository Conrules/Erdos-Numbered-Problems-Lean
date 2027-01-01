import ErdosGraph3.ChromaLocalWindow
import ErdosGraph3.ShortCriticalClique
import ErdosGraph3.ShortCriticalDeficit

/-!
# Order and edge ranges for the critical core

Take K colours as the target. An order at most 2(K−1)
minus 4(b+6) log(2K) suffices. The same proof works with an
edge bound or a small subgraph requiring at least K colours.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

def cutoff (K : ℕ) (b : ℝ) :=
  2*((K:ℝ)-1) - 4*(b+6)*log (2*K)

variable [Fintype V]

def eligible (G : SimpleGraph V) (K : ℕ) (b : ℝ) : Prop :=
  (Fintype.card V:ℝ) ≤ cutoff K b ∨
  2*(#G.edgeFinset:ℝ) ≤ ((K:ℝ)-1)*cutoff K b ∨
  ∃ S : Finset V, ¬ Bounds627.Paint G S (K-1) ∧ (#S:ℝ) ≤ cutoff K b

lemma core_for (p : 1 ≤ k) (h : ((k+1:ℕ):ℕ∞) ≤ G.chromaticNumber)
    (u : eligible G (k+1) a) :
    ∃ S, Critical G S k ∧ (#S:ℝ) ≤ cutoff (k+1) a := by
  obtain ⟨S,g⟩ := Short.from_chromatic h
  rcases u with w|w|⟨U,j,v⟩
  · exact ⟨S,g,(Nat.cast_le.mpr (card_le_univ S)).trans w⟩
  · rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at w
    have b : (#S:ℝ)*k ≤ 2*(#G.edgeFinset:ℝ) := by exact_mod_cast g.total
    rw [mul_comm] at b
    exact ⟨S,g,le_of_mul_le_mul_left (b.trans w) (Nat.cast_pos.mpr p)⟩
  rw [Nat.add_sub_cancel] at j
  obtain ⟨T,i,g⟩ := Stable.critical_subset j
  exact ⟨T,g,(Nat.cast_le.mpr (card_le_card i)).trans v⟩

omit [Fintype V] in
lemma inside (p : k+1 ≤ n) (v : 0 ≤ a) (w : (n:ℝ) ≤ cutoff (k+1) a) :
    (n:ℝ) + 4*(a+6)*log n ≤ 2*k := by
  rw [cutoff,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at w
  have y : 0 ≤ log (2*((k:ℝ)+1)) := log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])
  have i : (n:ℝ) ≤ 2*((k:ℝ)+1) := by
    linarith only [w,show 0 ≤ 4*(a+6)*log (2*((k:ℝ)+1)) by positivity]
  have t := log_le_log (Nat.cast_pos.mpr (by omega : 0 < n)) i
  linarith only [w,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4*(a+6))]

lemma size_gain (h : Critical G S k) (r : G.cliqueNum < k+1) :
    k+1+(k+1-G.cliqueNum)+1 ≤ #S := by
  by_contra! u
  have e := Short.deficit_one h.1 (by omega : #S ≤ k+2+(k-G.cliqueNum))
  omega

#print axioms core_for
#print axioms inside
#print axioms size_gain
end Bounds87.Dense
