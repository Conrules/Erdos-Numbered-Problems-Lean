import ErdosGraph3.CubeGuide

/-!
# A threshold saturating every forbidden pair

In dimension n choose m from ⌊n/2⌋ and ⌊n/2⌋+1 to have the
same parity as the size of the reflection set. On every gated
edge the reflected weights are t and t+1 with t congruent to m.
Thus the comparison with m agrees at the two ends, while the
parity switches. Exactly one endpoint is selected.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {B : Finset V} {i j : V} {m : ℕ} {x : Finset V}

def threshold (B : Finset V) (i : V) (m : ℕ) (x : Finset V) :=
  ((x.erase i).card % 2 = 0 ↔ m ≤ (reflect B i x).card)

def middle (n r : ℕ) := if n/2 % 2 = r % 2 then n/2 else n/2 + 1

theorem middle_spec (n r : ℕ) :
    n/2 ≤ middle n r ∧ middle n r ≤ n/2 + 1 ∧ middle n r % 2 = r % 2 := by
  unfold middle
  split <;> omega

theorem flips_count (B x : Finset V) :
    (flips B x).card + 2*(x ∩ B).card = x.card+B.card := by
  have dis : Disjoint (x \ B) (B \ x) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  rw [flips,card_union_of_disjoint dis]
  have a := card_sdiff_add_card_inter x B
  have b := card_sdiff_add_card_inter B x
  rw [inter_comm] at b
  omega

theorem reflect_parity (e : m % 2 = B.card % 2) (i : V) (x : Finset V) :
    (x.erase i).card % 2 = 0 ↔ (reflect B i x).card % 2 = m % 2 := by
  have t := flips_count B (x.erase i)
  unfold reflect
  omega

theorem threshold_flip (e : m % 2 = B.card % 2) (ne : j ≠ i) (u : gate B i j x) :
    threshold B i m (toggle j x) ↔ ¬threshold B i m x := by
  have r : m ≤ (reflect B i (toggle j x)).card ↔ m ≤ (reflect B i x).card := by
    rw [reflect_toggle ne]
    have a := (reflect_parity e i x).symm.trans u
    by_cases p : j ∈ reflect B i x
    · have b := mt a.mp (not_not.mpr p)
      have w := card_pos.mpr (show (reflect B i x).Nonempty from ⟨_,p⟩)
      rw [toggle,if_pos p,card_erase_of_mem p]
      omega
    · have b := a.mpr p
      rw [toggle,if_neg p,card_insert_of_notMem p]
      omega
  rw [threshold,threshold,r,erase_toggle ne,toggle_count]
  tauto

namespace Tournament
variable [Fintype V]

def target (T : Tournament V) (i : V) := middle (Fintype.card V) (T.out i).card

def optimal (T : Tournament V) : Rules V :=
  fun i x => if threshold (T.out i) i (T.target i) x then 1 else 0

omit [LinearOrder V] in
theorem target_mod (T : Tournament V) (i : V) :
    T.target i % 2 = (T.out i).card % 2 := (middle_spec _ _).2.2

theorem optimal_iff (T : Tournament V) (i : V) (x : Finset V) :
    T.optimal i x = 1 ↔ threshold (T.out i) i (T.target i) x := by
  simp [optimal]

theorem optimal_flip (T : Tournament V) (ne : j ≠ i) (u : gate (T.out i) i j x) :
    T.optimal i (toggle j x) = 1 ↔ T.optimal i x ≠ 1 := by
  rw [optimal_iff,threshold_flip (T.target_mod i) ne u,Ne,optimal_iff]

theorem optimal_blind (T : Tournament V) : Blind univ T.optimal := by
  intro i _ x
  have e : (insert i x).erase i = x.erase i := by ext; simp
  unfold optimal threshold reflect
  rw [e]

theorem optimal_respects (T : Tournament V) : T.Respects T.optimal :=
  fun _ _ ne _ v a b => (T.optimal_flip ne v).mp b a

theorem ordered_optimal (V : Type*) [LinearOrder V] [Fintype V] :
    (ordered V).optimal = parityCut univ (ordered V).target 0 := by
  funext i x
  unfold optimal parityCut
  split <;> split <;> first | rfl | contradiction

end Tournament

#print axioms threshold_flip
#print axioms Tournament.optimal_respects
end Bounds86
