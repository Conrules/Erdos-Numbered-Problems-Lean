import ErdosGraph3.BicliqueLocalFamily

/-!
# A necessary overlap condition

Apply the two-colour local counting lemma to the host edges.
Every Ramsey host has some heavily constrained edge.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

def red (G : SimpleGraph V) (T : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y) ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm,Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [Fintype V]

lemma avoids (i : T ∈ good (family G n) G.edgeFinset) : ¬arrows G n n := by
  intro h
  have u := (mem_good.mp i).2
  rcases h (red G T) (fun _ _ e => e.1) with m|m
  · obtain ⟨P,Q,p,q,j⟩ := copy_sets m
    have f : joined G P Q := fun _ a _ b => (j _ a _ b).1
    apply (u _ (mem_family.mpr ⟨P,Q,p,q,f,rfl⟩) f.sub).1
    intro e w
    obtain ⟨⟨x,y⟩,v,rfl⟩ := mem_image.mp w
    exact (j _ (mem_product.mp v).1 _ (mem_product.mp v).2).2
  obtain ⟨P,Q,p,q,j⟩ := copy_sets m
  have f : joined G P Q := fun _ a _ b => (j _ a _ b).1
  apply (u _ (mem_family.mpr ⟨P,Q,p,q,f,rfl⟩) f.sub).2
  apply Finset.disjoint_left.mpr
  intro e w l
  obtain ⟨⟨x,y⟩,v,rfl⟩ := mem_image.mp w
  have r := j _ (mem_product.mp v).1 _ (mem_product.mp v).2
  exact r.2 ⟨r.1,l⟩

theorem necessary (h : arrows G n n) (p : 2 ≤ n)
    (d0 : ∀ (S : Finset (Sym2 V)) (e : Sym2 V), #(active (family G n) S e) ≤ d) :
    (2:ℝ)^(n^2-1) < exp 1 * (n:ℝ)^2 * d := by
  have q : 4 ≤ n^2 := Nat.pow_le_pow_left p 2
  obtain ⟨b,l⟩ := Nat.exists_eq_succ_of_ne_zero (show n^2 ≠ 0 by omega)
  by_contra! c
  rw [←Nat.cast_pow,l,Nat.succ_sub_one,Nat.cast_succ] at c
  obtain ⟨z,a,u⟩ := allowance (by omega : 0 < b) c
  have t : System (family G n) b d := ⟨fun _ i => (size_family i).trans l,d0⟩
  obtain ⟨T,i⟩ := colour t a u G.edgeFinset
  exact avoids i h
#print axioms avoids
#print axioms necessary
end Bounds560.Local
