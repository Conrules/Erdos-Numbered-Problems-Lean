import ErdosGraph3.FiveHosts
import Mathlib.Data.Fintype.Powerset

/-!
# The five edge lists and their possible identifications

The alternatives for each host are obtained by permuting the first
three slots and interchanging the last two. A fibre of a vertex map
realising a rainbow list must contain any common neighbour of two
distinct members. For four of the hosts every such nontrivial fibre
is the entire vertex set. For the split host one additional kind of
identification is possible.
-/

namespace Bounds811.Five
open Finset
abbrev Pos := Fin 5
abbrev Link := Pos × Pos

def ordered (i j : Pos) : Link := (min i j,max i j)

def relabel (σ : Pos → Pos) (p : Link) : Link := ordered (σ p.1) (σ p.2)

theorem ordered_eq (i j u v : Pos) :
    ordered i j = ordered u v ↔ (i = u ∧ j = v) ∨ (i = v ∧ j = u) := by
  revert i j u v
  decide +kernel

deriving instance DecidableEq for Host

namespace Host

def edgeLists (k : Host) : List (List Link) :=
  k.options (0,1) (0,2) (1,2) (0,3) (1,3) (2,3) (0,4) (1,4) (2,4)

def edges (k : Host) := k.edgeLists.headD []

def Uses (k : Host) (i j : Pos) := ordered i j ∈ k.edges

instance usesDec (k : Host) (i j : Pos) : Decidable (k.Uses i j) := by
  unfold Uses
  infer_instance

private def act (a b c d e : Pos) : Pos → Pos
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

private def choices := [act 0 1 2 3 4,act 0 2 1 3 4,act 1 0 2 3 4,
  act 1 2 0 3 4,act 2 0 1 3 4,act 2 1 0 3 4,
  act 0 1 2 4 3,act 0 2 1 4 3,act 1 0 2 4 3,
  act 1 2 0 4 3,act 2 0 1 4 3,act 2 1 0 4 3]

def Aligned (σ : Pos → Pos) :=
  (σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2) ∧
  (σ 3 = 3 ∨ σ 3 = 4) ∧ (σ 4 = 3 ∨ σ 4 = 4)

instance alignedDec (σ : Pos → Pos) : Decidable (Aligned σ) := by
  unfold Aligned
  infer_instance

private def good (k : Host) (l : List Link) (σ : Pos → Pos) : Bool :=
  decide ((∀ i j, σ i = σ j → i = j) ∧ Aligned σ) &&
  decide ((k.edges.map (relabel σ)).Perm l)

set_option maxRecDepth 5000 in
private theorem enough (k : Host) :
    (k.edgeLists.all (fun l => choices.any (good k l))) = true := by
  cases k <;> decide +kernel

theorem orientations (k : Host) {l : List Link} (hl : l ∈ k.edgeLists) :
    ∃ σ : Pos → Pos, Function.Injective σ ∧ Aligned σ ∧ (k.edges.map (relabel σ)).Perm l := by
  obtain ⟨σ,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp (enough k) l hl)
  rw [good,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨σ,fun _ _ e => ok.1.1 _ _ e,ok.1.2,ok.2⟩

def Closed (k : Host) (S : Finset Pos) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ z, k.Uses i z → k.Uses j z → z ∈ S

instance closedDec (k : Host) (S : Finset Pos) : Decidable (k.Closed S) := by
  unfold Closed
  infer_instance

theorem sorted (k : Host) : ∀ p ∈ k.edges, p.1 < p.2 := by cases k <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem fibre (k : Host) :
    ∀ S, 2 ≤ #S → k.Closed S →
      S = univ ∨ (k = .split ∧ (S = {2,3} ∨ S = {2,4})) := by
  cases k <;> decide +kernel

#print axioms orientations
#print axioms fibre
end Host
end Bounds811.Five
