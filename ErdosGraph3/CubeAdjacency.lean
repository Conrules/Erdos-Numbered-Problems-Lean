import ErdosGraph3.CubeScore
import ErdosGraph3.StarForm
import Mathlib.Data.Fintype.Pi

/-!
# From graphs on bit vectors to directional rules

Here cube n uses the same one-coordinate adjacency as the
hypercube in Formal Conjectures. The equivalence vec identifies
subsets and Boolean words. Each pair of forbidden simultaneous
hits gives an actual copy of the four-cycle in the graph.
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph

abbrev Graph (n : ℕ) := SimpleGraph (Fin n → Bool)

/-- The adjacency predicate used in Formal Conjectures, stated
locally to avoid requiring its additional graph definitions. -/
def cube (n : ℕ) : Graph n where
  Adj x y := (univ.filter fun i => x i ≠ y i).card = 1
  symm := by
    constructor
    intro x y
    have e : (univ.filter fun i => x i ≠ y i) = (univ.filter fun i => y i ≠ x i) := by
      ext i
      simp [ne_comm]
    rw [e]
    exact id
  loopless := by constructor; intro x; simp

variable {n : ℕ} {i j : Fin n} {x y : Finset (Fin n)} {H : Graph n}

def vec (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun x i := decide (i ∈ x)
  invFun y := univ.filter (fun i => y i = true)
  left_inv := by intro x; ext i; simp
  right_inv := by intro y; funext i; simp

@[simp] theorem vec_apply : vec n x i = decide (i ∈ x) := rfl

theorem vec_toggle (i : Fin n) (x : Finset (Fin n)) :
    vec n (toggle i x) i = !(vec n x i) := by
  by_cases h : i ∈ x <;> simp [toggle,h]

theorem vec_other (h : j ≠ i) (x : Finset (Fin n)) :
    vec n (toggle i x) j = vec n x j := by simp [toggle_other h]

theorem toggle_injective (x : Finset (Fin n)) :
    Function.Injective (fun i => vec n (toggle i x)) := by
  intro i j h
  by_contra t
  have e := congrFun h i
  change vec n (toggle i x) i = vec n (toggle j x) i at e
  rw [vec_toggle,vec_other t] at e
  cases u : vec n x i <;> simp [u] at e

theorem cube_adj_iff {v : Fin n → Bool} :
    (cube n).Adj (vec n x) v ↔ ∃ i, v = vec n (toggle i x) := by
  change (univ.filter fun i => vec n x i ≠ v i).card = 1 ↔ _
  rw [card_eq_one]
  constructor
  · rintro ⟨a,ha⟩
    have b (j : Fin n) : vec n x j ≠ v j ↔ j = a := by
      simpa only [mem_filter,mem_univ,true_and,mem_singleton] using
        (show j ∈ (univ.filter fun i => vec n x i ≠ v i) ↔ j ∈ ({a} : Finset _) by rw [ha])
    refine ⟨a,?_⟩
    funext j
    by_cases g : j = a
    · subst j
      rw [vec_toggle]
      have t := (b a).mpr rfl
      cases u : vec n x a <;> cases w : v a <;> simp [u,w] at t ⊢
    · rw [vec_other g]
      exact (not_not.mp (mt (b j).mp g)).symm
  · rintro ⟨i,rfl⟩
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    by_cases g : j = i
    · subst j
      rw [vec_toggle]
      cases vec n x i <;> simp
    · simp [vec_other g,g]

def edgeRule (H : Graph n) : Rules (Fin n) :=
  fun i x => if H.Adj (vec n x) (vec n (toggle i x)) then 1 else 0

theorem edge_iff : edgeRule H i x = 1 ↔ H.Adj (vec n x) (vec n (toggle i x)) := by
  simp [edgeRule]

theorem edge_add (h : i ∉ x) :
    edgeRule H i x = 1 ↔ H.Adj (vec n x) (vec n (insert i x)) := by
  rw [edge_iff,toggle,if_neg h]

theorem edge_blind (H : Graph n) : Blind univ (edgeRule H) := by
  intro i _ x
  by_cases hi : i ∈ x
  · rw [insert_eq_of_mem hi]
  · have e : H.Adj (vec n (insert i x)) (vec n x) ↔ H.Adj (vec n x) (vec n (insert i x)) :=
      H.adj_comm _ _
    simp [edgeRule,toggle,hi,e]

theorem edge_square_free (h : ¬ cycleGraph 4 ⊑ H) :
    SquareFree univ (edgeRule H) := by
  intro i _ j _ lt x u v a b c d
  have ni : i ∉ insert j x := by simp [lt.ne,u]
  have nj : j ∉ insert i x := by simp [lt.ne',v]
  rw [edge_add u] at a
  rw [edge_add ni] at b
  rw [edge_add v] at c
  rw [edge_add nj,insert_comm j i] at d
  have m : vec n x ≠ vec n (insert i (insert j x)) := by
    intro e
    apply u
    rw [(vec n).injective e]
    exact mem_insert_self _ _
  have e := Bounds552.thin_of_no_cycle h m a d.symm c b.symm
  exact ni (by rw [← (vec n).injective e]; exact mem_insert_self _ _)

#print axioms cube_adj_iff
#print axioms edge_blind
#print axioms edge_square_free
end Bounds86
