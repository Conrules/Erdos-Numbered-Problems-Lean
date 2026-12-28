import ErdosGraph3.SizeBase

/-!
# Two triangles on a shared edge

A book with tips a and b pins down their entire common neighbourhood in
an H₅-free graph. The tuple count below is inspired by the clique argument
of Bradač, Gishboliner and Sudakov in §6 of https://arxiv.org/abs/2202.10388.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b : V}

def Book (G : SimpleGraph V) (x y a b : V) : Prop :=
  G.Adj x y ∧ a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b

lemma Book.rigid (h : Book G x y a b) (no : ¬ H5 ⊑ G)
    {z : V} (za : G.Adj z a) (zb : G.Adj z b) : z = x ∨ z = y := by
  obtain ⟨xy,ab,xa,ya,xb,yb⟩ := h
  by_contra! nz
  obtain ⟨zx,zy⟩ := nz
  apply no
  let f : Fin 5 → V := fun i => if i = 0 then a else if i = 1 then x else if i = 2 then y
    else if i = 3 then b else z
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xy.ne,xy.ne.symm,ab,Ne.symm ab,xa.ne,xa.ne.symm,ya.ne,ya.ne.symm,
        xb.ne,xb.ne.symm,yb.ne,yb.ne.symm,za.ne,za.ne.symm,zb.ne,zb.ne.symm,
        zx,Ne.symm zx,zy,Ne.symm zy]
  have hom : ∀ ⦃i j : Fin 5⦄, H5.Adj i j → G.Adj (f i) (f j) := by
    intro i j
    simp only [H5, sup_adj, edge_adj]
    fin_cases i <;> fin_cases j <;> first
      | exact fun h => (of_decide_eq_false rfl h).elim
      | simp [f,xa,xa.symm,ya,ya.symm,xb,xb.symm,yb,yb.symm,
          xy,xy.symm,za,za.symm,zb,zb.symm]
  exact ⟨⟨⟨f,fun e => hom e⟩,inj⟩⟩

lemma Book.unique (h : Book G x y a b) (no : ¬ H5 ⊑ G)
    {u v : V} (k : Book G u v a b) : (u,v) = (x,y) ∨ (u,v) = (y,x) := by
  obtain ⟨uv,_,ua,va,ub,vb⟩ := k
  rcases h.rigid no ua ub with rfl | rfl <;> rcases h.rigid no va vb with e | e
  all_goals first | exact (uv.ne e.symm).elim | simp [e]

lemma book_bound [Fintype V] (no : ¬ H5 ⊑ G) (a b : V) :
    ∑ x, ∑ y, (if Book G x y a b then 1 else 0 : ℕ) ≤ 2 := by
  let P : Finset (V × V) := univ.filter (fun p => Book G p.1 p.2 a b)
  have eq : (∑ x, ∑ y, (if Book G x y a b then 1 else 0 : ℕ)) = #P := by
    rw [show #P = ∑ p : V × V, (if Book G p.1 p.2 a b then 1 else 0 : ℕ) by
      simp [P], Fintype.sum_prod_type]
  rw [eq]
  by_cases h : P.Nonempty
  · obtain ⟨⟨x,y⟩,hp⟩ := h
    have ex : Book G x y a b := (mem_filter.mp hp).2
    have sub : P ⊆ {(x,y),(y,x)} := by
      rintro ⟨u,v⟩ huv
      rw [mem_insert,mem_singleton]
      exact ex.unique no (mem_filter.mp huv).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms Book.rigid
#print axioms book_bound
end Bounds567
