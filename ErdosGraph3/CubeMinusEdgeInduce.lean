import ErdosGraph3.CubeMinusEdgeRough

/-!
# The walk estimate inside a neighbourhood

The projected link from a set to itself is precisely
the total degree of its induced graph, so the coarse
volume estimate controls every triangle term.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

def incl (S : Finset V) : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

lemma restrict_degree (G : SimpleGraph V) (S : Finset V) (x : S) :
    D (G.comap (incl S)) x = #(into G x.val S) := by
  apply card_bij (fun y _ => y.val)
  · intro y hy
    have p := mem_ns.mp hy
    exact mem_inter.mpr ⟨mem_ns.mpr p,y.property⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  intro y hy
  obtain ⟨h,m⟩ := mem_inter.mp hy
  have p := mem_ns.mp h
  exact ⟨⟨y,m⟩,mem_ns.mpr p,rfl⟩

lemma restrict_volume (G : SimpleGraph V) (S : Finset V) :
    arcs G S S = volume (G.comap (incl S)) := by
  rw [arcs,← sum_attach S (fun x => #(into G x S)),volume]
  exact sum_congr rfl fun x _ => (restrict_degree G S x).symm

lemma induced_arcs (no : ¬cutCube ⊑ G) (S : Finset V) :
    (arcs G S S:ℝ) ≤ 4*(#S:ℝ)*√(#S) := by
  have f : G.comap (incl S) ⊑ G :=
    isContained_iff_exists_le_comap.mpr ⟨incl S,le_rfl⟩
  rw [restrict_volume]
  simpa using volume_rough (G := G.comap (incl S)) fun h => no (h.trans f)

theorem triangles (no : ¬cutCube ⊑ G) (x : V) :
    (link G x x:ℝ) ≤ 4*D G x*√(D G x) :=
  induced_arcs no (ns G x)

#print axioms restrict_volume
#print axioms induced_arcs
#print axioms triangles
end Bounds766.EdgeCube
