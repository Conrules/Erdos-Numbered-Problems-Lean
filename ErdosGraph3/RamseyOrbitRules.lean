import ErdosGraph3.RamseyOrbitList

/-!
# Rules constant on the reduced classes

On non-caterpillars the index is L times the initial singleton
count plus the left or smaller size at the first broad split.
The separate rule at uniformity eight computes a residue
recursively. It only needs symmetry at singleton splits.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def Stable (a : Bool) (f : Shape → Bool) :=
  ∀ ⦃t u⦄, Align a t u → f t = f u

def index (a : Bool) (L : ℕ) : Shape → ℕ
  | tip => 0
  | join p q =>
    if mass p = 1 ∨ mass q = 1 then L + index a L p + index a L q
    else if a then min (mass p) (mass q) else mass p

def table (a : Bool) (L D mask : ℕ) (t : Shape) :=
  mask.testBit (index a L t * D + gap t)

lemma Align.index_eq (e : Align a t u) (L : ℕ) : index a L t = index a L u := by
  induction e with
  | leaf => rfl
  | same l r i j => simp only [index,l.sizes.1,r.sizes.1,i,j]
  | @flip p q x y h l r i j =>
    rw [index,index,l.sizes.1,r.sizes.1,i,j]
    by_cases v : mass x = 1 ∨ mass y = 1
    · rw [if_pos v,if_pos v.symm]
      omega
    have z : a = true := h.resolve_right (by rwa [l.sizes.1,r.sizes.1])
    rw [if_neg v,if_neg (mt Or.symm v),if_pos z,if_pos z,min_comm]

lemma table_stable (a : Bool) (L D mask : ℕ) : Stable a (table a L D mask) := by
  intro t u e
  rw [table,table,e.index_eq,e.defect]

def residue : Shape → ℕ
  | tip => 0
  | join p q =>
    (if mass p = 1 ∨ mass q = 1 then 3*(residue p+residue q)+1
    else 2*residue p + residue q + 5) % 107

def rule8 (t : Shape) := (0x82c1014b51490278b20e604a0c : ℕ).testBit (residue t)

lemma Align.residue_eq (e : Align false t u) : residue t = residue u := by
  induction e with
  | leaf => rfl
  | same l r i j => simp only [residue,l.sizes.1,r.sizes.1,i,j]
  | @flip p q x y h l r i j =>
    have a := h.resolve_left (by decide)
    have b : mass y = 1 ∨ mass x = 1 := by rwa [←l.sizes.1,←r.sizes.1,or_comm]
    rw [residue,residue,if_pos a,if_pos b,i,j,add_comm (residue x)]

lemma stable8 : Stable false rule8 := by
  intro t u e
  rw [rule8,rule8,e.residue_eq]

#print axioms table_stable
#print axioms stable8
end Bounds562.Step.Orbit
