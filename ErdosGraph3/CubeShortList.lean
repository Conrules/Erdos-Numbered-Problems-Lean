import ErdosGraph3.CubeDiscard
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.Pigeonhole

/-!
# A dimension-free count of proposed removals

There are at most (NK)² large masks for the pivot, and at most
K of these are used in any one test. Count lists polynomially
in N for fixed K, using a separate powerset layer for each size.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {N K : ℕ}

def listCount (N K : ℕ) := (K+1) * ((N*K)^2+1)^K

def lists (N K : ℕ) (u : Finset V → ℝ) :=
  (range (K+1)).biUnion (fun t => powersetCard t (heavy (N*K) u))

theorem trim_list (N : ℕ) (u : Finset V → ℝ) {L : Finset (Finset V)} (s : L.card ≤ K) :
    trim N K u L ∈ lists N K u := by
  let T := trim N K u L
  have a : T ⊆ L := inter_subset_left
  exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le ((card_le_card a).trans s)),
    mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩

theorem lists_card (N K : ℕ) {u : Finset V → ℝ} (b : ∀ x, u x ^ 2 ≤ 1) :
    (lists N K u).card ≤ listCount N K := by
  rw [lists,listCount]
  have t (a : ℕ) (ha : a ∈ range (K+1)) :
      (powersetCard a (heavy (N*K) u)).card ≤ ((N*K)^2+1)^K := by
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans ?_
    exact (Nat.pow_le_pow_left ((heavy_card (N*K) b).trans (Nat.le_succ _)) a).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp ha)))
  simpa only [card_range] using card_biUnion_le_card_mul _ _ _ t

variable {X : Finset V → Prop} {f : Rules V} {J : Finset V} {i : V} {r : ℕ}

theorem repeat_cut (big : listCount N K * r < J.card)
    (pairs : ∀ j ∈ J, ∃ L, LowCross N K f i j L) (X : Finset V → Prop) :
    ∃ U ⊆ J, r < U.card ∧ ∃ D : Finset V → Prop,
      ∀ j ∈ U, ∃ L, LowCross N K f i j L ∧ D = cutOut N K X f i L := by
  let L (j : V) := if a : j ∈ J then Classical.choose (pairs j a) else ∅
  have p (j : V) (hj : j ∈ J) : LowCross N K f i j (L j) := by
    dsimp only [L]
    rw [dif_pos hj]
    exact Classical.choose_spec (pairs j hj)
  let u := restricted X f i
  let g (j : V) := trim N K u (L j)
  have h (j : V) (hj : j ∈ J) : g j ∈ lists N K u := trim_list N u (p j hj).size
  have z := lists_card N K (restricted_sq X f i)
  obtain ⟨T,_,t⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h
    ((Nat.mul_le_mul_right r z).trans_lt big)
  refine ⟨_,filter_subset _ _,t,bright N T u,?_⟩
  intro j hj
  obtain ⟨v,w⟩ := mem_filter.mp hj
  exact ⟨_,p _ v,congrArg (fun R => bright N R u) w.symm⟩

#print axioms lists_card
#print axioms repeat_cut
end Bounds86
