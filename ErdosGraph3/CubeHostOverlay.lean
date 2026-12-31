import ErdosGraph3.CubeHostStability

/-!
# Completing the diagonal blocks

The triples obtained on projecting a cube have distinct
images. One may therefore complete the fibres over loops
to cliques without invalidating the six-cycle argument
between distinct fibres.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} {G : SimpleGraph V} {π : V → U}
  {a b c d x y z w : V} {i j k l : Fin 4}

open Bounds766.Seven

lemma disjoint_words (i j : Fin 4) : evenWord i ≠ oddWord j := by
  have h : ∀ i j : Fin 4, index (evenWord i) ≠ index (oddWord j) := by decide
  exact fun e => h i j (congrArg index e)

theorem overlay {H : SimpleGraph V} (t : Three π) (c : Collapses π G) (b : SixFree π H)
    (sub : ∀ ⦃x y⦄, G.Adj x y → π x ≠ π y → H.Adj x y) :
    ¬ Q3 ⊑ G := by
  rintro ⟨φ⟩
  let r := φ ∘ evenWord
  let s := φ ∘ oddWord
  have a : Function.Injective r := φ.injective.comp even_inj
  have d : Function.Injective s := φ.injective.comp odd_inj
  have e (i j : Fin 4) (h : i ≠ j) : G.Adj (r i) (s j) := φ.toHom.map_rel' (cross h)
  have f (i j k l : Fin 4) (g : i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l) :
      π (r i) = π (r j) ∨ π (s k) = π (s l) :=
    c (e i k g.1) (e j k g.2.1) (e i l g.2.2.1) (e j l g.2.2.2)
  obtain ⟨i,j,k,ij,ik,jk,u,v⟩ := faces (t r a) (t s d)
    (f 0 1 2 3 (by decide)) (f 0 2 1 3 (by decide)) (f 0 3 1 2 (by decide))
    (f 1 2 0 3 (by decide)) (f 1 3 0 2 (by decide)) (f 2 3 0 1 (by decide))
  have diff (m n : Fin 4) : r m ≠ s n := φ.injective.ne (disjoint_words m n)
  have w : π (r i) ≠ π (s i) :=
    fun eq => t ![r i,r j,r k,s i]
      (four_inj (a.ne ij) (a.ne ik) (diff _ _) (a.ne jk) (diff _ _) (diff _ _))
      ⟨⟨u.1,u.2⟩,eq⟩
  have p {m n : Fin 4} (l : m ≠ n)
      (g : π (r i) = π (r m)) (h : π (s i) = π (s n)) : H.Adj (r m) (s n) :=
    sub (e m n l) (fun eq => w (g.trans (eq.trans h.symm)))
  exact b (triple_of_same a ij ik jk u) (triple_of_same d ij ik jk v)
    (p ij rfl v.1) (p ik rfl v.2) (p ij.symm u.1 rfl) (p jk u.1 v.2)
    (p ik.symm u.2 rfl) (p jk.symm u.2 v.1)

#print axioms disjoint_words
#print axioms overlay
end Bounds576.Host
