import ErdosGraph3.NormPairProjectLink

/-!
# Excluding a complete three-by-three bipartite graph

An infinite point on either side would put the opposite triple
in one class. Its common neighbourhood has at most two points.
If all six points are affine, use the original norm calculation.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {K I J : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {t : J ↪ I} {p q n r : ℕ}

lemma opposite {A : V K I J} {l : J} (u : Link σ a t (.inr l) A) :
    ∃ P, A = .inl P ∧ P.2 = t l := by
  cases A with
  | inl X => exact ⟨X,rfl,u⟩
  | inr j => exact False.elim u

variable {F G : Fin 3 → V K I J}

theorem affine_only (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (f : Function.Injective F) (g : Function.Injective G)
    (u : ∀ i j, Link σ a t (F i) (G j)) :
    ∀ i, ∃ P, F i = .inl P := by
  intro i
  cases v : F i with
  | inl P => exact ⟨P,rfl⟩
  | inr l =>
    have e (j) : Link σ a t (.inr l) (G j) := v ▸ u i j
    obtain ⟨P,x,x'⟩ := opposite (e 0)
    obtain ⟨Q,y,y'⟩ := opposite (e 1)
    obtain ⟨R,z,z'⟩ := opposite (e 2)
    have p : P ≠ Q := by rintro rfl; have := g (x.trans y.symm); omega
    have q : P ≠ R := by rintro rfl; have := g (x.trans z.symm); omega
    have r : Q ≠ R := by rintro rfl; have := g (y.trans z.symm); omega
    have b (j) : Common σ a t P Q R (F j) := by
      rw [Common,← x,← y,← z]
      exact ⟨(u j 0).swap,(u j 1).swap,(u j 2).swap⟩
    have c : Function.Injective (fun j => (F j).isLeft) :=
      fun j k t => f (side_inj h w p q r (y'.trans x'.symm) (z'.trans x'.symm) (b j) (b k) t)
    have d := Fintype.card_le_of_injective _ c
    norm_num at d

theorem free (σ : K →+* K) (h : ∀ k, a k ≠ 0) (w : Function.Injective a)
    (t : J ↪ I) : (completePair 3 3).Free (graph σ h t) := by
  rintro ⟨f⟩
  let L := fun i => f.toHom (Sum.inl i)
  let R := fun j => f.toHom (Sum.inr j)
  have l : Function.Injective L := f.injective.comp Sum.inl_injective
  have r : Function.Injective R := f.injective.comp Sum.inr_injective
  have u (i j) : Link σ a t (L i) (R j) :=
    f.toHom.map_rel' (show (completePair 3 3).Adj (Sum.inl i) (Sum.inr j) by
      simp [completePair,completeBipartiteGraph])
  choose A y using affine_only h w l r u
  choose B z using affine_only h w r l (fun i j => (u j i).swap)
  have b : Function.Injective A := fun i j e => l (by rw [y,y,e])
  have c : Function.Injective B := fun i j e => r (by rw [z,z,e])
  have d (i j) : Rel σ a (A i) (B j) := by
    have k := u i j
    rw [y,z] at k
    exact k
  rcases finite_case h w (b.ne (by decide : (0:Fin 3) ≠ 1))
    (b.ne (by decide : (0:Fin 3) ≠ 2)) (b.ne (by decide : (1:Fin 3) ≠ 2))
    (d 0 0) (d 0 1) (d 0 2) (d 1 0) (d 1 1) (d 1 2) (d 2 0) (d 2 1) (d 2 2)
    with i|i|i <;> have := c i <;> omega

#print axioms affine_only
#print axioms free
end Bounds714.Norm.Project
