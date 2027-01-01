import ErdosGraph3.ChromaLocalCopies

/-!
# A criterion for almost complete targets

Allow d exceptional pairs on each n-set. One application of
the local lemma rules out every monochromatic n-vertex graph
with at most d missing edges on the same host.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma pairs (p : 3 ≤ n) : n.choose 2 + 1 ≤ n^2 := by
  have t := Nat.choose_two_right n
  rw [t]
  have q := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have r : 9 ≤ n^2 := Nat.pow_le_pow_left p 2
  rw [sq] at r ⊢
  omega

variable [Fintype V]

theorem local_bound (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    (p : 3 ≤ n) (h : exp 1 * (n.choose 2:ℝ) * ((N-2).choose (n-2):ℝ) *
      (2*(n:ℝ)^(2*d)) ≤ 2^(n.choose 2)) :
    N < diagonalGraphRamsey G := by
  have q : 3 ≤ n.choose 2 :=
    (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 p)
  obtain ⟨b,g⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n.choose 2 ≠ 0)
  let P : Finset (Fin N) := univ
  have j := Local.system_of_cliques P g
  have a : #P = N := card_univ.trans (Fintype.card_fin N)
  rw [a] at j
  have l : ∀ B ∈ Local.cliques P n, (#(bad d B):ℝ) ≤ 2*(n:ℝ)^(2*d) := by
    intro B i
    have r : #B = n.choose 2 := (j.size _ i).trans g.symm
    have v := count_bad d B
    rw [r] at v
    have t : #(bad d B) ≤ 2*n^(2*d) := by
      rw [pow_mul]
      exact v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pairs p) d))
    exact_mod_cast t
  rw [g,Nat.cast_succ] at h
  obtain ⟨T,i⟩ := Pattern.local_lemma j l (by omega) (by positivity) h (P.powersetCard 2)
  simpa using avoids e u i

#print axioms pairs
#print axioms local_bound
end Bounds87.Dense
