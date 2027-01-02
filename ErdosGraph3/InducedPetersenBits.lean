import ErdosGraph3.InducedPetersenPaths

/-!
# Six bits for a Petersen subgraph

The even-degree constraints at nine vertices recover every
remaining edge from the six initial choices.
-/

noncomputable section
namespace Bounds614.Petersen
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Assembly (Witness)

variable {P Q J : Finset (Fin 15)} {A : Finset (Fin 10)} {k n t m : ℕ}

def bit (J : Finset (Fin 15)) (i : Fin 15) : Bool := decide (i ∈ J)

lemma xor_step {i j l : Fin 15} (u : i ≠ j) (v : i ≠ l) (w : j ≠ l)
    (h : Even (#(({i,j,l} : Finset (Fin 15)).filter (· ∈ J)))) :
    bit J l = Bool.xor (bit J i) (bit J j) := by
  rw [card_filter,sum_insert (by simp [u,v]),sum_pair w] at h
  by_cases a : i ∈ J <;> by_cases b : j ∈ J <;> by_cases c : l ∈ J <;>
    simp [bit,a,b,c,Nat.even_iff] at h ⊢


lemma follow (h : Euler (J.image edge)) (x : Fin 10) (i j l : Fin 15)
    (u : i ≠ j) (v : i ≠ l) (w : j ≠ l)
    (e : univ.filter (fun m => x ∈ edge m) = {i,j,l}) :
    bit J l = Bool.xor (bit J i) (bit J j) :=
  xor_step u v w (Twelve.parity (x:=x) (P:=J) (f:=edge) (D:={i,j,l}) distinct h e)

/-- Four spokes, one outer edge and one inner edge suffice. -/
def word (a b c d r s : Bool) : Fin 15 → Bool :=
  let r1 := Bool.xor r b
  let r2 := Bool.xor r1 c
  let r3 := Bool.xor r2 d
  let r4 := Bool.xor r a
  let e := Bool.xor r3 r4
  let s2 := Bool.xor s c
  let s4 := Bool.xor s2 e
  let s1 := Bool.xor s4 b
  let s3 := Bool.xor s1 d
  ![r,r1,r2,r3,r4,a,b,c,d,e,s,s1,s2,s3,s4]

lemma recurrence (h : Euler (J.image edge)) :
    bit J = word (bit J 5) (bit J 6) (bit J 7) (bit J 8) (bit J 0) (bit J 10) := by
  have h1 := follow h 1 0 6 1 (by decide) (by decide) (by decide) (by decide)
  have h2 := follow h 2 1 7 2 (by decide) (by decide) (by decide) (by decide)
  have h3 := follow h 3 2 8 3 (by decide) (by decide) (by decide) (by decide)
  have h4 := follow h 0 0 5 4 (by decide) (by decide) (by decide) (by decide)
  have h9 := follow h 4 3 4 9 (by decide) (by decide) (by decide) (by decide)
  have h12 := follow h 7 10 7 12 (by decide) (by decide) (by decide) (by decide)
  have h14 := follow h 9 12 9 14 (by decide) (by decide) (by decide) (by decide)
  have h11 := follow h 6 14 6 11 (by decide) (by decide) (by decide) (by decide)
  have h13 := follow h 8 11 8 13 (by decide) (by decide) (by decide) (by decide)
  funext i
  fin_cases i <;> simp [word,h13,h11,h14,h12,h9,h4,h3,h2,h1]

def paths (a b c d r s : Bool) := univ.filter fun i => word a b c d r s i = true

theorem code (h : Euler (J.image edge)) : ∃ a b c d r s, J = paths a b c d r s := by
  refine ⟨bit J 5,bit J 6,bit J 7,bit J 8,bit J 0,bit J 10,?_⟩
  unfold paths
  rw [←recurrence h]
  ext i
  simp [bit]

#print axioms recurrence
#print axioms code
end Bounds614.Petersen
