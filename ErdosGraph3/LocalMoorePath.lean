import ErdosGraph3.LocalMooreRotate
import ErdosGraph3.LocalMooreCopy

/-!
# Examples at all larger orders

The extension adds two edges per vertex indefinitely.
Relabelling preserves the count on the entire vertex set.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

theorem extend (n : ℕ) (i : 15 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
      Thin G ∧ Square.NoTri G ∧ #(edges G univ) = 2*n-4 ∧ ∃ x a b c, Turn G x a b c := by
  induction n, i using Nat.le_induction with
  | base =>
    exact ⟨Fin 15,inferInstance,Order15.graph,Fintype.card_fin _,Order15.square_free,
      Order15.triangle_free,Order15.size,_,_,_,_,start⟩
  | succ n i ih =>
    obtain ⟨V,I,G,l,u,v,a,x,y,z,w,f⟩ := ih
    refine ⟨Option V,inferInstance,add G {x,y},?_,square_add u f.apart,
      triangle_add v f.apart,?_,_,_,_,_,f.rotate⟩
    · simp [l]
    rw [add_size,a,card_pair f.xa]
    omega

variable {W : Type}

lemma relabel [Fintype V] [Fintype W] (e : V ≃ W) (G : SimpleGraph V) :
    #(edges (G.comap e.symm) univ) = #(edges G univ) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← handshake,← handshake]
  symm
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have v : near (G.comap e.symm) univ (e x) = (near G univ x).image e := by
    ext y
    simp only [mem_near,mem_univ,true_and,mem_image]
    change G.Adj (e.symm (e x)) (e.symm y) ↔ _
    rw [e.symm_apply_apply]
    exact ⟨fun h => ⟨_,h,e.apply_symm_apply _⟩,
      fun ⟨w,h,f⟩ => by subst y; rwa [e.symm_apply_apply]⟩
  rw [deg,deg,v,card_image_of_injective _ e.injective]
#print axioms extend
#print axioms relabel
end Bounds667.Moore
