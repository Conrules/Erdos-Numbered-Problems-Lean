import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Four-cycles and stars, Erdős 85 and 552

Use the two-colour Ramsey formulation from Formal Conjectures.
The order parameter of the star is the number of leaves. The
other extremal function is the minimum degree forcing a four-cycle
on the specified number of vertices. Containment allows chords.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph
open scoped Classical

def ramsey (n : ℕ) : ℕ := sInf {N : ℕ | ∀ G : SimpleGraph (Fin N),
    cycleGraph 4 ⊑ G ∨ completeBipartiteGraph (Fin 1) (Fin n) ⊑ Gᶜ}

def force4 (n : ℕ) : ℕ := sInf {k : ℕ | ∀ G : SimpleGraph (Fin n),
    G.minDegree ≥ k → cycleGraph 4 ⊑ G}

variable {V : Type} {G : SimpleGraph V} {n N d : ℕ}

def Thin (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y a b : V⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

theorem thin_of_no_cycle (no : ¬ cycleGraph 4 ⊑ G) : Thin G := by
  intro x y a b xy xa ya xb yb
  by_contra ab
  apply no
  let f : Fin 4 → V := fun i => if i = 0 then x else if i = 1 then a else if i = 2 then y else b
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xy,xy.symm,ab,Ne.symm ab,xa.ne,xa.ne.symm,ya.ne,ya.ne.symm,xb.ne,xb.ne.symm,
        yb.ne,yb.ne.symm]
  have hom : ∀ ⦃i j : Fin 4⦄, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun h => (of_decide_eq_false rfl h).elim
      | simp [f,xa,xa.symm,ya,ya.symm,xb,xb.symm,yb,yb.symm]
  exact ⟨⟨⟨f,fun s => hom s⟩,inj⟩⟩

theorem Thin.no_cycle (h : Thin G) : ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨e⟩
  have ne : e 0 ≠ e 2 := e.injective.ne (by decide)
  have t : e 1 = e 3 := h ne (e.toHom.map_rel' (by decide)) (e.toHom.map_rel' (by decide))
    (e.toHom.map_rel' (by decide)) (e.toHom.map_rel' (by decide))
  exact (show (1 : Fin 4) ≠ 3 by decide) (e.injective t)

theorem star_of_degree [Fintype V] [DecidableRel G.Adj] {x : V} (h : n ≤ G.degree x) :
    completeBipartiteGraph (Fin 1) (Fin n) ⊑ G := by
  have q : Fintype.card (Fin n) ≤ Fintype.card (G.neighborFinset x) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_neighborFinset_eq_degree]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le q
  let f : Fin 1 ⊕ Fin n → V := Sum.elim (fun _ => x) (fun i => (e i).val)
  have a (i : Fin n) : G.Adj x (e i).val := (G.mem_neighborFinset _ _).mp (e i).property
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact ((a j).ne h).elim
    · exact ((a i).ne h.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))
  have hom : ∀ ⦃i j⦄, (completeBipartiteGraph (Fin 1) (Fin n)).Adj i j → G.Adj (f i) (f j) := by
    rintro (i|i) (j|j) h
    · simp [completeBipartiteGraph] at h
    · exact a j
    · exact (a i).symm
    · simp [completeBipartiteGraph] at h
  exact ⟨⟨⟨f,fun s => hom s⟩,inj⟩⟩

theorem degree_of_no_star [Fintype V] [DecidableRel G.Adj]
    (card : Fintype.card V = n+d)
    (no : ¬ completeBipartiteGraph (Fin 1) (Fin n) ⊑ Gᶜ) (x : V) :
    d ≤ G.degree x := by
  have e := G.degree_compl x
  have a : Gᶜ.degree x < n := lt_of_not_ge (fun g => no (star_of_degree g))
  omega

theorem ramsey_upper (sz : N = n+d)
    (h : ∀ G : SimpleGraph (Fin N), Thin G → (∀ x, d ≤ G.degree x) → False) :
    ramsey n ≤ N := by
  apply csInf_le'
  intro G
  by_contra z
  have no := not_or.mp z
  exact h G (thin_of_no_cycle no.1) (degree_of_no_star (n := n) (by simpa using sz) no.2)

theorem force4_upper (h : ∀ G : SimpleGraph (Fin N), Thin G → (∀ x, d ≤ G.degree x) → False) :
    force4 N ≤ d := by
  apply csInf_le'
  intro G b
  by_contra no
  exact h G (thin_of_no_cycle no) (fun x => b.trans (G.minDegree_le_degree x))

#print axioms ramsey_upper
#print axioms force4_upper
end Bounds552
