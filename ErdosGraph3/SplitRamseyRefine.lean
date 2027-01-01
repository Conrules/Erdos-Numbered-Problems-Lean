import ErdosGraph3.SplitRamseyPlan

/-!
# The whole refinement and its final contradiction

The bound is simultaneous for all classes in the current list.
It returns just one law. The root has no red clique of the target
size, so a large enough ambient space and sufficiently small total
pair error rule out the existence of the required cuts.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {F : Family V L} {c : Finset V → Bool} {E G A : SimpleGraph V}
  {D B δ : ℝ}

variable {P : Plan p L} {S : Finset (SimpleGraph V)}

theorem refine_all (z : Provides F c P n q) (np : 1 ≤ n) (v : i ≤ p)
    (m : #S * n^i ≤ q)
    (u : ∀ E ∈ S, Rare F c σ (P.radius i) (P.depth i) (i+1) E) :
    ∃ ν : Law V, Dom (P.radius i) ν σ ∧ ∀ E ∈ S, pairs ν E ≤ (n+1:ℝ)^i*P.δ := by
  induction i generalizing S σ with
  | zero =>
    have a := Dom.refl σ (zero_le_one.trans (P.laws 0 v))
    refine ⟨σ,a,fun E e => ?_⟩
    rw [pow_zero,one_mul]
    exact ((u E e).pair a (P.cost 0 v)).trans P.start
  | succ i ih =>
    have l : 1 ≤ n^(i+1) := one_le_pow₀ np
    have h : #S ≤ q := (Nat.le_mul_of_pos_right _ l).trans m
    obtain ⟨μ,T,j,x,y,k⟩ := next_level z v h u
    have t : #T*n^i ≤ q := by
      apply (Nat.mul_le_mul_right _ x).trans
      rwa [mul_assoc,←pow_succ']
    obtain ⟨ν,g,w⟩ := ih (by omega) t y
    refine ⟨ν,g.comp j (P.law_step i v),fun E e => (k ν g _ w E e).trans ?_⟩
    have b : 1 ≤ (n+1:ℝ)^i := one_le_pow₀ (by simp)
    rw [pow_succ]
    linarith only [le_mul_of_one_le_left P.nonneg b]

theorem last_law (z : Provides F c P n q) (np : 1 ≤ n) (m : n^p ≤ q)
    (x : Step.Avoid c 3 (2^(p+1)) true) (σ : Law V) :
    ∃ ν : Law V, Dom (P.radius p) ν σ ∧ pairs ν ⊤ ≤ (n+1:ℝ)^p * P.δ := by
  have h : ∀ E ∈ ({⊤} : Finset (SimpleGraph V)),
      Rare F c σ (P.radius p) (P.depth p) (p+1) E := by
    intro E _
    apply Rare.empty
    intro y g
    exact x _ g.1 g.2.2
  obtain ⟨ν,j,k⟩ := refine_all z np le_rfl (by simpa using m) h
  exact ⟨ν,j,k _ (mem_singleton_self _)⟩

theorem contradiction_at {N : ℕ} {F : Family (Fin N) L} {c : Finset (Fin N) → Bool}
    (z : Provides F c P n q) (np : 1 ≤ n) (m : n^p ≤ q)
    (x : Step.Avoid c 3 (2^(p+1)) true)
    (a : (n+1:ℝ)^p * P.δ ≤ 1/4) (j : 2*exp (P.radius p) ≤ N) : False := by
  have g : (0:ℝ) < N := (by positivity : 0 < 2*exp (P.radius p)).trans_le j
  have e : 0 < N := by exact_mod_cast g
  obtain ⟨ν,l,w⟩ := last_law z np m x (Law.uniform e)
  have t : ∀ v, ν v ≤ 1/2 := by
    intro v
    refine (l v).trans ?_
    change exp (P.radius p) * (N:ℝ)⁻¹ ≤ _
    rw [←div_eq_mul_inv,div_le_iff₀ g]
    linarith only [j]
  linarith only [w,a,spread ν t]

#print axioms refine_all
#print axioms last_law
#print axioms contradiction_at
end Bounds562.Split
