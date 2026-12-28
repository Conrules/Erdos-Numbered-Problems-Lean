import ErdosGraph3.CubeRigidClassify
import ErdosGraph3.CubeDenseExact

/-!
# Uniqueness up to renaming coordinates

Use equivalences on the four fibers to identify any equal
partition with the residue classes modulo four. The equality
of edge rules is pointwise at all words and directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

open Bounds86.Dense
variable {a : Fin n → Fin 4}

theorem lane_equal (e : n = 4*d) : EqualBlocks d (@lane n) := by
  intro c
  have t : block (@lane n) c = lineSet n n c := by
    ext i
    rw [mem_block,lineSet,mem_filter,active,mem_filter]
    simp only [mem_univ,i.isLt,and_self,true_and,eq_comm]
  rw [t,line_card (le_refl _)]
  omega

theorem permute {b : Fin n → Fin 4} (ha : EqualBlocks d a) (hb : EqualBlocks d b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, b (σ i) = a i := by
  have h (c : Fin 4) : Fintype.card {i // a i = c} = Fintype.card {i // b i = c} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact (ha c).trans (hb c).symm
  let r (c : Fin 4) := Fintype.equivOfCardEq (h c)
  exact ⟨Equiv.ofFiberEquiv r,Equiv.ofFiberEquiv_map r⟩

theorem rename (σ : Equiv.Perm (Fin n)) (e : ∀ i, lane (σ i) = a i)
    (i : Fin n) (x : Finset (Fin n)) :
    code a i x = edgeRule (graph n n) (σ i) (x.image σ) := by
  have u : walk n (x.image σ) = state a x := by
    rw [walk,sum_image σ.injective.injOn,state]
    refine sum_congr rfl fun j _ => ?_
    rw [inc,if_pos (σ j).isLt,e]
  simp only [graph_rule,liftRule,(σ i).isLt,true_and,shade,u,e,code,eq_comm (a := a i)]

theorem standard (e : n = 4*d) :
    (∃ a : Fin n → Fin 4, EqualBlocks d a ∧ f = code a) ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i x, f i x = edgeRule (graph n n) (σ i) (x.image σ) := by
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨σ,b⟩ := permute h (lane_equal e)
    exact ⟨σ,rename σ b⟩
  rintro ⟨σ,b⟩
  let a := fun i => lane (σ i)
  refine ⟨a,?_,funext fun i => funext fun x =>
    (b i x).trans (rename σ (a := a) (fun _ => rfl) i x).symm⟩
  intro c
  have t : (block a c).image σ = block (@lane n) c := by
    ext i
    rw [mem_image,mem_block]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_block (a := a) (i := j)).mp hj
    intro hi
    exact ⟨σ.symm i,mem_block.mpr (by simp [a,hi]),σ.apply_symm_apply i⟩
  rw [← card_image_of_injective _ σ.injective,t,lane_equal e c]

end Rigid

#print axioms Rigid.lane_equal
#print axioms Rigid.permute
#print axioms Rigid.rename
#print axioms Rigid.standard
end Bounds86
