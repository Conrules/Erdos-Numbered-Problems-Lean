import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# A four-by-three array with one special row

We use the symmetric square in Javi Lopez, "Avoiding rainbow K₄,₅
and counting rainbow K₃,₄", §3, in the field coordinates there.
Point 11 and colour 11 stand for infinity. The diagonal colour
is 11. On the other points colour c joins infinity to c, and
c+u to c+2u for u in {1,3,4,5,9} modulo 11.

https://github.com/Javilop/erdos-811-bicliques/tree/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/multiplicity

All finite data and tests below are constructed for this proof.
The three ordinary rows come from the square; the special first
row allows arbitrary colours.
-/

namespace Bounds811.Twelve

abbrev I := Fin 12
abbrev J := Fin 3
abbrev R := Fin 4

def L : I → I → I :=
  ![![11,10,4,8,7,6,1,3,5,2,9,0],
    ![10,11,0,5,9,8,7,2,4,6,3,1],
    ![4,0,11,1,6,10,9,8,3,5,7,2],
    ![8,5,1,11,2,7,0,10,9,4,6,3],
    ![7,9,6,2,11,3,8,1,0,10,5,4],
    ![6,8,10,7,3,11,4,9,2,1,0,5],
    ![1,7,9,0,8,4,11,5,10,3,2,6],
    ![3,2,8,10,1,9,5,11,6,0,4,7],
    ![5,4,3,9,0,2,10,6,11,7,1,8],
    ![2,6,5,4,10,1,3,0,7,11,8,9],
    ![9,3,7,6,5,0,2,4,1,8,11,10],
    ![0,1,2,3,4,5,6,7,8,9,10,11]]

theorem symm (i j : I) : L i j = L j i := by
  revert i j
  decide +kernel

theorem diag (i : I) : L i i = 11 := by
  revert i
  decide +kernel

theorem row (i : I) : Function.Injective (L i) := by
  unfold Function.Injective
  revert i
  decide +kernel

theorem col (j : I) : Function.Injective (fun i => L i j) := by
  intro i k he
  exact row j (by rw [symm j i,symm j k]; exact he)

theorem diag_iff (i j : I) : L i j = 11 ↔ i = j :=
  ⟨fun h => row i (h.trans (diag i).symm) |>.symm, by rintro rfl; exact diag _⟩

theorem onto (i : I) : Function.Surjective (L i) :=
  (Finite.injective_iff_bijective.mp (row i)).2

def join {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) : Fin (n+1) → α :=
  Fin.cons a v

@[simp] theorem join_zero {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    join a v 0 = a := rfl

@[simp] theorem join_succ {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) (i : Fin n) :
    join a v i.succ = v i := Fin.cons_succ _ _ _

def board (g u v : J → I) (ij : R × J) : I :=
  join (g ij.2) (fun i => L (u i) (v ij.2)) ij.1

def Full (g u v : J → I) : Prop := Function.Injective (board g u v)

variable {g u v : J → I}

@[simp] theorem top (i : J) : board g u v (0,i) = g i := rfl

@[simp] theorem rest (i j : J) : board g u v (i.succ,j) = L (u i) (v j) := by
  simp [board]

theorem Full.rows (h : Full g u v) : Function.Injective u := by
  intro i j he
  have ha : (i.succ,(0:J)) = (j.succ,0) := h (by simp [he])
  exact Fin.succ_injective _ (congrArg Prod.fst ha)

theorem Full.cols (h : Full g u v) : Function.Injective v := by
  intro i j he
  have ha : ((0:J).succ,i) = ((0:J).succ,j) := h (by rw [rest (0:J) i,rest (0:J) j,he])
  exact congrArg Prod.snd ha

abbrev Tail (α : Type*) := (J → α) × (Fin 2 → α)

def first (a c : I) (q : Tail I) := join c fun j => L a (q.2 j)

def Fits (a b c : I) (q : Tail I) : Prop :=
  Full (first a c q) q.1 (join b q.2)

#print axioms row
#print axioms Full.cols
end Bounds811.Twelve
