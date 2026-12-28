import ErdosGraph3.CubeRigidPermute

/-!
# Every minimizer at density 3/4 in dimensions divisible by four

For the unrestricted square-count problem associated to
https://www.erdosproblems.com/86, when n is a positive
multiple of four the minimizer is unique up to a permutation
of the directions. In particular no translations are needed.
This concerns dense graphs and leaves the square-free problem open.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Bounds86.Dense Rigid

variable {n d : ℕ} {H : Graph n}

theorem erdos_86_quarter_blocks (p : 0 < d) (v : n = 4*d) (h : H ≤ cube n)
    (e : 2^n * (3*n) ≤ 8 * H.edgeSet.ncard) :
    squareCount H = squareCount (graph n n) ↔
      ∃ a : Fin n → Fin 4, EqualBlocks d a ∧ edgeRule H = code a := by
  have hn : 3 ≤ n := by omega
  rw [← show 4*n-n = 3*n by omega] at e
  rw [erdos_86_dense_equality hn (le_refl _) h e,show n / 4 = d by omega]
  constructor
  · rintro ⟨_,u,r⟩
    have w (x) : (Rigid.lost (edgeRule H) x).card = d ∨
        (Rigid.lost (edgeRule H) x).card = d+1 := u x
    have a : PackedLaw d (edgeRule H) :=
      ⟨⟨edge_blind H,r⟩,p,v.le,fun x => by have := w x; omega⟩
    have t : ∃ i x, edgeRule H i x = 1 := by
      by_contra! z
      have all : Rigid.lost (edgeRule H) ∅ = univ :=
        eq_univ_of_forall fun i => mem_lost.mpr (z i ∅)
      have z' := w ∅
      rw [all,card_univ,Fintype.card_fin] at z'
      omega
    exact (a.classify t).2
  rintro ⟨a,b,t⟩
  have c (x) : holes (code a) x = d := code_degree b x
  rw [t]
  refine ⟨?_,fun x => Or.inl (c x),(code_law a).rule⟩
  have u : 2 * (H.edgeSet.ncard : ℝ) = (2:ℝ)^n * (n-(n:ℝ)/4) := by
    rw [edge_exact h,t,mean]
    simp only [c,(uniform _).const]
    have w : (n:ℝ) = 4*d := by exact_mod_cast v
    linarith
  rw [← graph_edges hn (le_refl _),mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
    Nat.cast_inj] at u
  exact u

theorem erdos_86_quarter_classification (p : 0 < d) (v : n = 4*d) (h : H ≤ cube n)
    (e : 2^n * (3*n) ≤ 8 * H.edgeSet.ncard) :
    squareCount H = squareCount (graph n n) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i x,
        edgeRule H i x = edgeRule (graph n n) (σ i) (x.image σ) :=
  (erdos_86_quarter_blocks p v h e).trans (standard v)

theorem erdos_86_quarter_minimizer (p : 0 < d) (v : n = 4*d) (h : H ≤ cube n)
    (e : 2^n * (3*n) ≤ 8 * H.edgeSet.ncard) :
    (∀ K : Graph n, K ≤ cube n → 2^n * (3*n) ≤ 8 * K.edgeSet.ncard →
      squareCount H ≤ squareCount K) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i x,
        edgeRule H i x = edgeRule (graph n n) (σ i) (x.image σ) := by
  have hn : 3 ≤ n := by omega
  have r : 8 * (graph n n).edgeSet.ncard = 2^n * (3*n) := by
    have a : 8 * ((graph n n).edgeSet.ncard : ℝ) = (2:ℝ)^n * (3*n) := by
      linarith only [graph_edges hn (le_refl _)]
    exact_mod_cast a
  have low (K : Graph n) (u : K ≤ cube n) (b : 2^n * (3*n) ≤ 8 * K.edgeSet.ncard) :
      squareCount (graph n n) ≤ squareCount K := by
    have b' : (2:ℝ)^n * (n-(n:ℝ)/4) ≤ 2 * (K.edgeSet.ncard : ℝ) := by
      have l : (2:ℝ)^n * (3*n) ≤ 8 * (K.edgeSet.ncard : ℝ) := by exact_mod_cast b
      linarith
    have k := Dense.lower u (slope_pos (by omega) (show 4*(n/4) ≤ n by omega)).le b'
    rw [← graph_squares hn (le_refl _)] at k
    exact_mod_cast (show (squareCount (graph n n) : ℝ) ≤ squareCount K by linarith only [k])
  rw [← erdos_86_quarter_classification p v h e]
  exact ⟨fun z => le_antisymm (z _ (graph_sub _ _) r.ge) (low _ h e),
    fun z K u b => z.le.trans (low K u b)⟩

#print axioms erdos_86_quarter_blocks
#print axioms erdos_86_quarter_classification
#print axioms erdos_86_quarter_minimizer
end Bounds86
