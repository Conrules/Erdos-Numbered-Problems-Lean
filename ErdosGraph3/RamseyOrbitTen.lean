import ErdosGraph3.RamseyOrbitCheck

/-!
# The asymmetric step at input uniformity 10

The colour rule allows branch swaps at singleton splits.
The kernel checks the reduced lists on 12 and 13 leaves.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def rule10 := table false 11 7
  0x10200000000000000000000000000000000108100800000000000000408000000000009082020c0200000007001c0020a1c000000624a0038006830000

set_option maxHeartbeats 64000000 in
theorem red10 : test false rule10 10 12 1 true = true := by decide +kernel

-- Splitting by the first branch keeps the kernel's peak memory small.
private def branch (i : ℕ) :=
  ((trees false i).flatMap fun p => (trees false (11-i)).map (join p)).all
    (passes rule10 false 2 2)

set_option maxHeartbeats 20000000
private theorem part0 : branch 0 = true := by decide +kernel
private theorem part1 : branch 1 = true := by decide +kernel
private theorem part2 : branch 2 = true := by decide +kernel
private theorem part3 : branch 3 = true := by decide +kernel
private theorem part4 : branch 4 = true := by decide +kernel
private theorem part5 : branch 5 = true := by decide +kernel
private theorem part6 : branch 6 = true := by decide +kernel
private theorem part7 : branch 7 = true := by decide +kernel
private theorem part8 : branch 8 = true := by decide +kernel
private theorem part9 : branch 9 = true := by decide +kernel
private theorem part10 : branch 10 = true := by decide +kernel

private lemma checked (i : ℕ) (h : i < 11) : branch i = true := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10

theorem blue10 : test false rule10 10 13 2 false = true := by
  change (trees false (11+1)).all (passes rule10 false 2 2) = true
  rw [trees]
  apply List.all_eq_true.mpr
  intro t g
  obtain ⟨i,_,l⟩ := List.mem_flatMap.mp g
  have x : i.val < 11 := List.mem_range.mp i.property
  exact List.all_eq_true.mp (checked _ x) t l

theorem step10 (x : 11 ≤ k) (y : 11 ≤ m) (g : Off (Fin n) 10 k m) :
    Off (Word n) 11 (k+1) (m+2) :=
  apply_tests (i := 11) (table_stable _ _ _ _) (by decide) (by decide) red10 blue10 x y g

#print axioms red10
#print axioms blue10
#print axioms step10
end Bounds562.Step.Orbit
