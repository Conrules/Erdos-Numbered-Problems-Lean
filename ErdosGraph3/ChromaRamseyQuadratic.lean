import ErdosGraph3.ChromaRamseyLinear

/-!
# Erdős 87. Uniform comparison for quadratically many edges

Fix C. Any number of vertices is allowed when the
edge count is at most C times the square of the chromatic
number. The same bound applies to any graph with a
subgraph on at most Ck vertices of the same chromatic
number, regardless of the total edge count.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

def eligible (G : SimpleGraph V) (k c : ℕ) :=
  #G.edgeFinset ≤ c*k^2 ∨ ∃ S, #S ≤ c*k ∧ ¬ Bounds627.Paint G S (k-1)

def exponent (c : ℕ) := weight (max 64 (32*c))

lemma exponent_range (c : ℕ) : 0 < exponent c ∧ exponent c < 1 :=
  ⟨weight_pos _,weight_lt (le_max_left _ _)⟩

lemma core_small (h : G.chromaticNumber = ((k+1:ℕ):ℕ∞)) (t : 0 < k)
    (e : eligible G (k+1) b) :
    ∃ S, ¬ Bounds627.Paint G S k ∧ 4 * #S ≤ max 64 (32*b) * k := by
  have a : k+1 ≤ 2*k := by omega
  have u := Nat.mul_le_mul_right k (le_max_right 64 (32*b))
  rcases e with e|⟨S,i,q⟩
  · obtain ⟨S,i⟩ := critical h
    refine ⟨S,i.1,?_⟩
    have r := Nat.mul_le_mul_left b (Nat.pow_le_pow_left a 2)
    apply Nat.le_of_mul_le_mul_right _ t
    linarith only [e,r,i.total,Nat.mul_le_mul_right k u]
  rw [Nat.add_sub_cancel] at q
  exact ⟨S,q,by linarith only [i,Nat.mul_le_mul_left b a,u,Nat.zero_le (b*k)]⟩

theorem erdos_87_interpolation (h : G.chromaticNumber = (k:ℕ∞))
    (t : 2 ≤ k) (e : eligible G k b) :
    level k * ((diag k:ℝ)/level k)^exponent b ≤ (diagonalGraphRamsey G:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨S,i,q⟩ := core_small h (by omega) e
  exact linear_core i (le_max_left _ _) q (nonempty_clique h (Nat.succ_pos k))

#print axioms exponent_range
#print axioms core_small
#print axioms erdos_87_interpolation
end Bounds87
