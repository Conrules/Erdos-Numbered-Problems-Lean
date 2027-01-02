import ErdosGraph3.InducedTwelveSelect

/-!
# Encoding even edge sets of the Wagner graph

The parity equation at each successive rim vertex recovers the
next rim bit. Only five independent choices need to be tested.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Junction (SafeAt share)
open Assembly (Witness)

variable {P Q J : Finset (Fin 12)} {A : Finset (Fin 8)} {k n t m : ℕ}


def bit (J : Finset (Fin 12)) (i : Fin 12) : Bool := decide (i ∈ J)

lemma xor_step {i j l : Fin 12} (u : i ≠ j) (v : i ≠ l) (w : j ≠ l)
    (h : Even (#(({i,j,l} : Finset (Fin 12)).filter (· ∈ J)))) :
    bit J l = Bool.xor (bit J i) (bit J j) := by
  rw [card_filter,sum_insert (by simp [u,v]),sum_pair w] at h
  by_cases a : i ∈ J <;> by_cases b : j ∈ J <;> by_cases c : l ∈ J <;>
    simp [bit,a,b,c,Nat.even_iff] at h ⊢

abbrev edge := Squares.ends false

lemma follow (h : Euler (J.image edge)) (x : Fin 8) (i j l : Fin 12)
    (u : i ≠ j) (v : i ≠ l) (w : j ≠ l)
    (e : univ.filter (fun m => x ∈ edge m) = {i,j,l}) :
    bit J l = Bool.xor (bit J i) (bit J j) :=
  xor_step u v w (parity (x:=x) (P:=J) (f:=edge) (D:={i,j,l}) (Squares.ends_inj false) h e)

/-- Four chord bits and the bit for rim edge zero determine every edge. -/
def word (a b c d r : Bool) : Fin 12 → Bool :=
  let s := Bool.xor r b
  let t := Bool.xor s c
  let u := Bool.xor t d
  let v := Bool.xor u a
  let w := Bool.xor v b
  let x := Bool.xor w c
  let y := Bool.xor x d
  ![r,s,t,u,v,w,x,y,a,b,c,d]

lemma recurrence (h : Euler (J.image edge)) :
    bit J = word (bit J 8) (bit J 9) (bit J 10) (bit J 11) (bit J 0) := by
  have h1 := follow h 1 0 9 1 (by decide) (by decide) (by decide) (by decide)
  have h2 := follow h 2 1 10 2 (by decide) (by decide) (by decide) (by decide)
  have h3 := follow h 3 2 11 3 (by decide) (by decide) (by decide) (by decide)
  have h4 := follow h 4 3 8 4 (by decide) (by decide) (by decide) (by decide)
  have h5 := follow h 5 4 9 5 (by decide) (by decide) (by decide) (by decide)
  have h6 := follow h 6 5 10 6 (by decide) (by decide) (by decide) (by decide)
  have h7 := follow h 7 6 11 7 (by decide) (by decide) (by decide) (by decide)
  funext i
  fin_cases i <;> simp [word,h7,h6,h5,h4,h3,h2,h1]

def paths (a b c d r : Bool) := univ.filter fun i => word a b c d r i = true

theorem code (h : Euler (J.image edge)) : ∃ a b c d r, J = paths a b c d r := by
  refine ⟨bit J 8,bit J 9,bit J 10,bit J 11,bit J 0,?_⟩
  unfold paths
  rw [←recurrence h]
  ext i
  simp [bit]

#print axioms xor_step
#print axioms recurrence
#print axioms code
end Bounds614.Twelve
