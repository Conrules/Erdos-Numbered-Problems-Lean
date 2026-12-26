import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Sum colourings for Erdős 558

We use the formulation in Formal Conjectures with an edge
labelling of the complete graph. For the lower bound on
R_k(K_{2,t}) take a cover of the residues modulo n by k
lists. Each list and any nontrivial translate must intersect
in fewer than t places. The edge colour is chosen from a
list containing the sum of its endpoints.
-/

namespace Bounds558
open SimpleGraph Finset
variable {k n t N s : ℕ}

def Forces (k s t N : ℕ) : Prop :=
  ∀ C : TopEdgeLabeling (Fin N) (Fin k),
    ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i

def overlaps (n d : ℕ) (row : List ℕ) : List ℕ :=
  row.filter fun x => decide ((x+d)%n ∈ row)

structure Valid (n t : ℕ) [NeZero n] (rows : Fin k → List ℕ) : Prop where
  cover : ∀ x : Fin n, ∃ i, x.val ∈ rows i
  bound : ∀ i, ∀ d : Fin n, d ≠ 0 → (overlaps n d.val (rows i)).length < t

variable [NeZero n] {rows : Fin k → List ℕ}

theorem Valid.limit (h : Valid n t rows) {x y : Fin n} (ne : x ≠ y)
    (i : Fin k) (w : Fin t → Fin n) (inj : Function.Injective w)
    (l : ∀ a, (x+w a).val ∈ rows i) (r : ∀ a, (y+w a).val ∈ rows i) : False := by
  let d := y-x
  have dn : d ≠ 0 := sub_ne_zero.mpr ne.symm
  let L := overlaps n d.val (rows i)
  have mem (a : Fin t) : (x+w a).val ∈ L.toFinset := by
    have e : x+w a+d = y+w a := by
      unfold d
      rw [add_right_comm,add_sub_cancel]
    unfold L overlaps
    rw [List.mem_toFinset,List.mem_filter]
    refine ⟨l a,decide_eq_true ?_⟩
    rw [← Fin.val_add,e]
    exact r a
  let g : Fin t → ↥L.toFinset := fun a => ⟨_,mem a⟩
  have b : Function.Injective g := by
    intro a b eq
    exact inj (add_left_cancel (Fin.ext (congrArg Subtype.val eq)))
  have a := Fintype.card_le_of_injective g b
  rw [Fintype.card_fin,Fintype.card_coe] at a
  exact (not_le.mpr (h.bound i d dn)) (a.trans (List.toFinset_card_le L))

theorem Valid.avoid (h : Valid n t rows) (le : N ≤ n) : ¬ Forces k 2 t N := by
  choose c hc using h.cover
  let f : Fin N ↪ Fin n := Fin.castLEEmb le
  let C : TopEdgeLabeling (Fin N) (Fin k) := EdgeLabeling.mk
    (fun x y _ => c (f x + f y)) (fun x y _ => congrArg c (add_comm _ _))
  have a (i : Fin k) (x y) (e : (C.labelGraph i).Adj x y) : (f x + f y).val ∈ rows i := by
    obtain ⟨_,e⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp e
    change c (f x + f y) = i at e
    rw [← e]
    exact hc _
  intro force
  obtain ⟨i,⟨g⟩⟩ := force C
  have ne : f (g (.inl 0)) ≠ f (g (.inl 1)) :=
    f.injective.ne (g.injective.ne (fun e => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj e)))
  apply h.limit ne i (fun j => f (g (.inr j)))
  · exact fun _ _ e => Sum.inr.inj (g.injective (f.injective e))
  · exact fun j => a i _ _ (g.toHom.map_rel' (by simp [completeBipartiteGraph]))
  · exact fun j => a i _ _ (g.toHom.map_rel' (by simp [completeBipartiteGraph]))

theorem Valid.lower (h : Valid n t rows) (f : Forces k 2 t N) : n+1 ≤ N :=
  Nat.lt_of_not_ge fun le => h.avoid le f

#print axioms Valid.lower
end Bounds558
