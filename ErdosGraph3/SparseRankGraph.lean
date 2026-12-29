import ErdosGraph3.SparseRankAsymptotic
import ErdosGraph3.ForcingGrowthFinite

/-!
# Erdős 766. Realizing the family as a simple graph

All copies are allowed, including copies having isolated
vertices. A forbidden pattern may be chosen after the host.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

open SimpleGraph Filter

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

variable {U I : Finset (Finset (Fin n))}

def graph (I : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ {u,v} ∈ I
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pair_injection : Function.Injective (Sym2.toFinset (α := Fin n)) := by
  intro u v e
  exact Sym2.ext fun i => by rw [← Sym2.mem_toFinset,e,Sym2.mem_toFinset]

lemma realized (u : Uniform 2 I) : (graph I).edgeSet.ncard = #I := by
  have t : (graph I).edgeFinset.image Sym2.toFinset = I := by
    ext e
    constructor
    · intro h
      obtain ⟨z,j,rfl⟩ := mem_image.mp h
      induction z using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset,mem_edgeSet] at j
        rw [Sym2.toFinset_mk_eq]
        exact j.2
    intro h
    obtain ⟨x,y,w,rfl⟩ := card_eq_two.mp (u h)
    refine mem_image.mpr ⟨s(x,y),?_,Sym2.toFinset_mk_eq⟩
    rw [mem_edgeFinset,mem_edgeSet]
    exact ⟨w,h⟩
  rw [edges,← card_image_of_injective _ pair_injection,t]

theorem trace_family {H : SimpleGraph (Fin k)} (w : H ⊑ graph I) :
    ∃ A ⊆ I, order A ≤ k ∧ #A = H.edgeSet.ncard := by
  obtain ⟨f⟩ := w
  let g (z : Sym2 (Fin k)) := z.toFinset.image f.toHom
  have i : Function.Injective g := (image_injective f.injective).comp pair_injection
  refine ⟨H.edgeFinset.image g,?_,?_,?_⟩
  · intro e h
    obtain ⟨z,j,rfl⟩ := mem_image.mp h
    induction z using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet] at j
      simp only [g,Sym2.toFinset_mk_eq,image_insert,image_singleton]
      exact (f.toHom.map_rel' j).2
  · have q : verts (H.edgeFinset.image g) ⊆ univ.image f.toHom := by
      intro x hx
      obtain ⟨e,h,j⟩ := mem_verts.mp hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      obtain ⟨y,_,rfl⟩ := mem_image.mp j
      exact mem_image_of_mem _ (mem_univ y)
    exact (card_le_card q).trans (card_image_le.trans (by simp))
  rw [card_image_of_injective _ i,edges]

theorem Strict.host (u : Strict a b 2 (2+b) I) (ha : 0 < a) (i : I ⊆ ambient 2 n) :
    #I < forcingNumber n (2+b) (a+1) := by
  by_contra! h
  have e := realized ((ambient_uniform ..).sub i)
  obtain ⟨H,t,w⟩ := force_above (h.trans_eq e.symm) (graph I) rfl
  obtain ⟨A,j,q,m⟩ := trace_family w
  have := u.excludes ha j q
  omega

#print axioms realized
#print axioms trace_family
#print axioms Strict.host
end Bounds766.Rank
