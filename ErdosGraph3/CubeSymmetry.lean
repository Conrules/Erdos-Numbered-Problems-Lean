import ErdosGraph3.CubeLocal
import ErdosGraph3.CubeSplit

/-!
# A finite exceptional-direction bound for Erdős problem 86

See https://www.erdosproblems.com/86. Suppose the rule for each
direction is separately symmetric in the earlier and later bits.
The rules can vary with the direction, and the remaining coordinates
are entirely unrestricted. For any positive integer N and δ with
Nδ > 6, fewer than N(2N²+1) of these directions can have density
at least (1+δ)/2 if all their squares are forbidden.

The recurrence uses the probability that some block in a given
tail is obstructed. The event for the first block and the event
for the remaining tail are disjoint.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J K : Finset V} {f : Rules V}

def occurs (I J : Finset V) (f : Rules V) (x : Finset V) :=
  ∃ A : Block I, A.support ⊆ J ∧ A.Bad f x

theorem event_sum (sym : SideSymmetric I f) (sq : SquareFree I f)
    (A : Block I) (a : A.support ⊆ J) (b : K ⊆ J)
    (e : ∀ i ∈ A.support, ∀ j ∈ K, i < j) (x : Finset V) :
    ind (A.Bad f x) + ind (occurs I K f x) ≤ ind (occurs I J f x) := by
  by_cases v : occurs I K f x
  · obtain ⟨B,hB,t⟩ := v
    have n : ¬A.Bad f x := fun u => separated sym sq A B
      (fun i hi j hj => e i hi j (hB hj)) x u t
    have r : occurs I J f x := ⟨B,hB.trans b,t⟩
    rw [ind,if_neg n,zero_add]
    exact (ind_le _).trans_eq (by simp [ind,r])
  · rw [show ind (occurs I K f x) = 0 by simp [ind,v],add_zero]
    by_cases u : A.Bad f x
    · have r : occurs I J f x := ⟨A,a,u⟩
      simp [ind,u,r]
    · rw [ind,if_neg u]
      exact ind_nn _

variable [Fintype V]

def chance (I J : Finset V) (f : Rules V) :=
  (uniform V).E fun x => ind (occurs I J f x)

theorem block_count (sym : SideSymmetric I f) (sq : SquareFree I f) (h : Blind I f)
    {N : ℕ} (hp : 0 < N) {δ : ℝ} (m : ℕ)
    (u : J ⊆ I) (hi : ∀ i ∈ J, δ ≤ bias f i)
    (size : m * (2 * N^2 + 1) ≤ J.card) :
    m * δ ≤ 4 * chance I J f + m * (2 / (N : ℝ)) := by
  induction m generalizing J with
  | zero =>
    have nn : 0 ≤ chance I J f := (uniform V).nnE fun x => ind_nn _
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact mul_nonneg (by norm_num) nn
  | succ m ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨A,K,a,l,r,b,c,d⟩ := split_block u (s := N^2) (by omega)
    have p := ih (b.trans u) (fun i t => hi i (b t)) (by omega)
    have g := (hi _ (a A.center)).trans (A.local_bias h hp l r)
    have t := (uniform V).mono (event_sum sym sq A a b d)
    rw [(uniform V).add] at t
    change A.obstruction f + chance I K f ≤ chance I J f at t
    rw [Nat.cast_succ]
    linarith only [p,g,t]

theorem side_symmetric_bound (sym : SideSymmetric I f) (sq : SquareFree I f)
    (h : Blind I f) {N : ℕ} (hp : 0 < N) {δ : ℝ} (big : 6 < (N : ℝ) * δ)
    (u : J ⊆ I) (hi : ∀ i ∈ J, δ ≤ bias f i) :
    J.card < N * (2 * N^2 + 1) := by
  by_contra! z
  have p := block_count sym sq h hp N u hi z
  have g : chance I J f ≤ 1 := (uniform V).le fun _ => ind_le _
  rw [mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (N : ℝ) ≠ 0)] at p
  linarith only [p,big,g]

#print axioms block_count
#print axioms side_symmetric_bound
end Bounds86
