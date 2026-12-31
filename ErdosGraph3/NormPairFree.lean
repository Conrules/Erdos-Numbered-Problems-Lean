import ErdosGraph3.NormPairCenter

/-!
# No complete bipartite graph with three vertices per side

The projective norm graph argument of Alon, Rónyai and Szabó
at s = 3 works with arbitrary injective nonzero labels.
A second pair of centres just translates the position by a
nonzero amount, so three common neighbours cannot occur.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

open Bounds567.Packing

theorem at_most_two (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (l : P ≠ Q) (m : P ≠ R) (b : Q ≠ R)
    (u : Joined σ a P X) (v : Joined σ a P Y) (s : Joined σ a P Z)
    (i : Joined σ a Q X) (j : Joined σ a Q Y) (k : Joined σ a Q Z)
    (e : Joined σ a R X) (f : Joined σ a R Y) (g : Joined σ a R Z) :
    X = Y ∨ X = Z ∨ Y = Z := by
  let d := (R.1-P.1)⁻¹ - (Q.1-P.1)⁻¹
  have z : d ≠ 0 := sub_ne_zero.mpr (fun y => b
    (i.equal e h w (sub_left_inj.mp (inv_injective y.symm))))
  have t (A : K × I) : position P Q A + d = position P R A := by
    unfold position d
    ring
  have c := two_solutions z (equation u i h w l) (equation v j h w l) (equation s k h w l)
    (c := radius σ a P R) (by rw [t]; exact equation u e h w m)
    (by rw [t]; exact equation v f h w m) (by rw [t]; exact equation s g h w m)
  exact c.imp (position_eq u v h w)
    (Or.imp (position_eq u s h w) (position_eq v s h w))

def graph (σ : K →+* K) (a : I → K) : SimpleGraph (K × I) where
  Adj P X := P ≠ X ∧ Joined σ a P X
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.swap⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

theorem free (σ : K →+* K) (h : ∀ k, a k ≠ 0) (w : Function.Injective a) :
    (completePair 3 3).Free (graph σ a) := by
  rintro ⟨f⟩
  let L := fun i => f.toHom (Sum.inl i)
  let R := fun j => f.toHom (Sum.inr j)
  have l : Function.Injective L := f.injective.comp Sum.inl_injective
  have r : Function.Injective R := f.injective.comp Sum.inr_injective
  have u (i j) : Joined σ a (L i) (R j) :=
    (f.toHom.map_rel' (show (completePair 3 3).Adj (Sum.inl i) (Sum.inr j) by
      simp [completePair,completeBipartiteGraph])).2
  rcases at_most_two h w (l.ne (by decide : (0:Fin 3) ≠ 1))
    (l.ne (by decide : (0:Fin 3) ≠ 2)) (l.ne (by decide : (1:Fin 3) ≠ 2))
    (u 0 0) (u 0 1) (u 0 2) (u 1 0) (u 1 1) (u 1 2) (u 2 0) (u 2 1) (u 2 2)
    with z|z|z <;> have := r z <;> omega

#print axioms at_most_two
#print axioms free
end Bounds714.Norm
