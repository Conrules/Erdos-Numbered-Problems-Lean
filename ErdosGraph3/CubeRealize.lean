import ErdosGraph3.CubeOrdered
import ErdosGraph3.CubeTotal

/-!
# Realizing a directional rule as a subgraph of the cube

A direction rule that ignores its own bit gives an undirected
graph. Conversely, every four-cycle in the cube uses two axes,
so the test on lower endpoints suffices to exclude all copies.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V} {i j : V}

@[simp] theorem mem_toggle_self (i : V) (x : Finset V) : i ∈ toggle i x ↔ i ∉ x := by
  by_cases h : i ∈ x <;> simp [toggle,h]

theorem toggle_comm (i j : V) (x : Finset V) :
    toggle i (toggle j x) = toggle j (toggle i x) := by
  by_cases t : i = j
  · rw [t]
  ext k
  by_cases u : k = i
  · subst k
    simp [toggle_other t]
  by_cases v : k = j
  · subst k
    simp [toggle_other (Ne.symm t)]
  simp [toggle_other u,toggle_other v]

theorem Blind.toggle (c : Blind I f) (hi : i ∈ I) (x : Finset V) :
    f i (Bounds86.toggle i x) = f i x := by
  by_cases e : i ∈ x
  · have h := c i hi (x.erase i)
    rw [insert_erase e] at h
    rw [Bounds86.toggle,if_pos e,h]
  · rw [Bounds86.toggle,if_neg e,c i hi]

theorem SquareFree.any (q : SquareFree I f) (c : Blind I f)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (x : Finset V)
    (a : f i x = 1) (b : f i (toggle j x) = 1) (d : f j x = 1)
    (e : f j (toggle i x) = 1) : False := by
  have both (u v : V) (n : u ≠ v) (hu : u ∈ I)
      (z : f u x = 1) (w : f u (toggle v x) = 1) :
      f u ((x.erase u).erase v) = 1 ∧ f u (insert v ((x.erase u).erase v)) = 1 := by
    have t (y : Finset V) : f u (y.erase u) = f u y := by
      by_cases m : u ∈ y
      · rw [← c u hu (y.erase u),insert_erase m]
      · rw [erase_eq_of_notMem m]
    rw [erase_right_comm,t,← erase_insert_of_ne n.symm,t]
    by_cases h : v ∈ x
    · rw [toggle,if_pos h] at w
      exact ⟨w,by rwa [insert_erase h]⟩
    · rw [toggle,if_neg h] at w
      rw [erase_eq_of_notMem h]
      exact ⟨z,w⟩
  obtain ⟨u,v⟩ := both i j ne hi a b
  have t := both j i ne.symm hj d e
  rw [erase_right_comm] at t
  rcases ne.lt_or_gt with lt|lt
  · exact q i hi j hj lt _ (by simp) (by simp) u v t.1 t.2
  · exact q j hj i hi lt _ (by simp) (by simp) t.1 t.2 u v

variable {n : ℕ} {H : Graph n}

def realize {g : Rules (Fin n)} (c : Blind univ g) : Graph n where
  Adj x y := ∃ i, y = vec n (toggle i ((vec n).symm x)) ∧ g i ((vec n).symm x) = 1
  symm := by
    constructor
    rintro x y ⟨i,rfl,t⟩
    exact ⟨i,by simp [toggle_twice],by simp [c.toggle (mem_univ i),t]⟩
  loopless := by
    constructor
    rintro x ⟨i,e,_⟩
    have y := congrArg (vec n).symm e
    rw [Equiv.symm_apply_apply] at y
    have w := congrArg (fun z => i ∈ z) y
    simp only [mem_toggle_self,eq_iff_iff] at w
    tauto

theorem realize_sub {g : Rules (Fin n)} (c : Blind univ g) : realize c ≤ cube n := by
  rintro x y ⟨i,e,_⟩
  simpa using (show (cube n).Adj (vec n ((vec n).symm x)) y from
    cube_adj_iff.mpr ⟨i,e⟩)

theorem realize_rule {g : Rules (Fin n)} (c : Blind univ g) : edgeRule (realize c) = g := by
  funext i x
  have v : edgeRule (realize c) i x = 1 ↔ g i x = 1 := by
    rw [edge_iff]
    change (∃ j, vec n (toggle i x) = vec n (toggle j ((vec n).symm (vec n x))) ∧
      g j ((vec n).symm (vec n x)) = 1) ↔ _
    rw [Equiv.symm_apply_apply]
    constructor
    · rintro ⟨j,e,t⟩
      rwa [toggle_injective x e]
    · exact fun t => ⟨i,rfl,t⟩
  have e : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
  exact e _ _ v

#print axioms SquareFree.any
#print axioms realize_sub
#print axioms realize_rule
end Bounds86
