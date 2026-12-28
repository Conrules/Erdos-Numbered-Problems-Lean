import ErdosGraph3.Q3Bits
import ErdosGraph3.Q3SixBound

/-!
# Excluding a six-cycle between two neighbourhoods

The endpoints x and y belong to opposite sides of a cut. A six-cycle
between the neighbours of y other than x and those of x other than y
gives the cube. The pair xy itself can have either colour.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

open SimpleGraph
variable {V : Type*} {A B : Finset V} {G : SimpleGraph V}

def four (x a u w : V) (i : Fin 4) :=
  if i = 0 then x else if i = 1 then a else if i = 2 then u else w

lemma four_inj {x a u w : V} (ax : a ≠ x) (ux : u ≠ x) (wx : w ≠ x)
    (au : a ≠ u) (aw : a ≠ w) (uw : u ≠ w) : Function.Injective (four x a u w) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [four,ax,ux,wx,au,aw,uw,Ne.symm ax,Ne.symm ux,Ne.symm wx,Ne.symm au,Ne.symm aw,Ne.symm uw]

lemma four_mem {x a u w : V} (hx : x ∈ A) (ha : a ∈ A) (hu : u ∈ A) (hw : w ∈ A)
    (i : Fin 4) : four x a u w i ∈ A := by
  fin_cases i <;> simp [four,hx,ha,hu,hw]

theorem no_six_link (dis : Disjoint A B) (no : ¬ Q3 ⊑ G)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    NoSix G.Adj ((col G.Adj A y).erase x) ((row G.Adj B x).erase y) := by
  rintro ⟨a,b⟩ hp ⟨u,v⟩ hq ⟨w,z⟩ hr
  by_contra! ne
  obtain ⟨uw,vz⟩ := ne
  obtain ⟨pa,pb⟩ := mem_product.mp hp
  obtain ⟨eq,au,bv,av,ub⟩ := mem_through.mp hq
  obtain ⟨er,aw,bz,az,wb⟩ := mem_through.mp hr
  obtain ⟨qu,qv,uv⟩ := mem_grid.mp eq
  obtain ⟨rw',rz,wz⟩ := mem_grid.mp er
  have left (i : V) (hi : i ∈ (col G.Adj A y).erase x) :
      i ≠ x ∧ i ∈ A ∧ G.Adj i y := by simpa [col] using hi
  have right (i : V) (hi : i ∈ (row G.Adj B x).erase y) :
      i ≠ y ∧ i ∈ B ∧ G.Adj x i := by simpa [row] using hi
  obtain ⟨ax,ha,ay⟩ := left a pa
  obtain ⟨ux,hu,uy⟩ := left u qu
  obtain ⟨wx,hw,wy⟩ := left w rw'
  obtain ⟨by',hb,xb⟩ := right b pb
  obtain ⟨vy,hv,xv⟩ := right v qv
  obtain ⟨zy,hz,xz⟩ := right z rz
  apply no
  apply cube_of_arrays (four x a u w) (four y b z v)
    (four_inj ax ux wx au aw uw) (four_inj by' zy vy bz bv (Ne.symm vz))
  · intro i j e
    have g := four_mem hx ha hu hw i
    rw [e] at g
    exact Finset.disjoint_left.mp dis g (four_mem hy hb hz hv j)
  · change G.Adj a v at av
    change G.Adj u b at ub
    change G.Adj u v at uv
    change G.Adj a z at az
    change G.Adj w b at wb
    change G.Adj w z at wz
    intro i j
    fin_cases i <;> fin_cases j <;> simp [four,xb,xz,xv,ay,az,av,uy,ub,uv,wy,wb,wz]

#print axioms no_six_link
end Bounds567.Cube
