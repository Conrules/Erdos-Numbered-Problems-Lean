import ErdosGraph3.OctetConflict
import ErdosGraph3.OctetSorted

/-!
# Filtering the first three cuts

Sorted triples are checked using the nine-cell test. A fourth
row is used only to read off the column bits. There are fifteen
survivors before identifying reorderings of the three rows.
-/

namespace Bounds811.Octet
open Finset

def goodThree (a b c : ℕ) :=
  [805306373,50331698,3146498,208898,286261523,285282323,269553923,33620273,2163473,205073,268567073,17895698,17891873,16912673,1184273].contains (key3 a b c)

def sortedHeads : List (ℕ × ℕ × ℕ) :=
  [(7,7,7), (7,7,56), (7,11,21), (7,11,25), (7,11,112), (7,25,11), (7,25,42), (7,25,97), (7,25,98), (7,25,104), (7,56,7), (7,56,56), (7,56,67), (7,56,73), (7,56,88)]

private def witness (a b c : ℕ) :=
  let t := a+256*b+65536*c
  if t == 722695 then 65281 else
  if t == 461575 then 511 else
  if t == 723719 then 65791 else
  if t == 1640199 then 65282 else
  if t == 465159 then 767 else
  if t == 1644807 then 524543 else
  if t == 1248007 then 15139587 else
  if t == 854791 then 16187649 else
  if t == 3214087 then 197618 else
  if t == 2300167 then 252419 else
  if t == 2693383 then 13502729 else
  if t == 1837831 then 197619 else
  if t == 923911 then 456198 else
  if t == 1710343 then 16521240 else
  if t == 3410695 then 16712704 else
  if t == 3672839 then 589568 else
  if t == 2496775 then 16711681 else
  if t == 3676423 then 65281 else
  if t == 735239 then 524543 else
  if t == 1652743 then 511 else
  if t == 14686471 then 4212318 else
  if t == 12662791 then 1103382 else
  if t == 13121543 then 15860274 else
  0

def after (u : ℕ) := cuts.filter (step u)

private theorem test_heads :
    (after 0).all fun a => (after (diff a)).all fun b =>
    (after (diff a ||| diff b)).all fun c =>
      (goodThree a b c && sortedHeads.contains (a,b,c)) ||
        rejects (prefixWord a b c) (witness a b c) := by
  decide +kernel

variable {V : Type*} [Fintype V] (F : Frame V) {i j k l : I}

theorem Frame.head_check (h : distinct i j k l) (hs : Sorted (F.face i j k l)) :
    goodThree (F.wall i j) (F.wall i k) (F.wall j k) ∧
    (F.wall i j,F.wall i k,F.wall j k) ∈ sortedHeads := by
  have h₁ := List.all_eq_true.mp test_heads _ (List.mem_filter.mpr ⟨F.valid i j h.1,hs.1⟩)
  have h₂ := List.all_eq_true.mp h₁ _ (List.mem_filter.mpr ⟨F.valid i k h.2.1,hs.2.1⟩)
  have h₃ := List.all_eq_true.mp h₂ _ (List.mem_filter.mpr ⟨F.valid j k h.2.2.1,hs.2.2.1⟩)
  rw [Bool.or_eq_true,Bool.and_eq_true] at h₃
  rcases h₃ with ⟨g,hg⟩|no
  · exact ⟨g,List.contains_iff_mem.mp hg⟩
  exact (F.no_rejection (F.in_prefix h) no).elim

theorem Frame.three (h : distinct i j k l) :
    goodThree (F.wall i j) (F.wall i k) (F.wall j k) := by
  obtain ⟨p,hp⟩ := (F.face i j k l).normalize
  have hs : Sorted ((F.relabel p).face i j k l) := sorted_of hp
  have h₁ := ((F.relabel p).head_check h hs).1
  simp only [goodThree,relabel,key3_relabel] at h₁
  exact h₁

#print axioms Frame.head_check
#print axioms Frame.three
end Bounds811.Octet
