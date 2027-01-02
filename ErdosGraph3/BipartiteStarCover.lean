import ErdosGraph3.BipartiteMomentNumber

/-!
# Covering edges by graphs of bounded degree

For the star case of Erdős 558, the covering relations may
overlap. Choosing a colour once in the increasing order of
the two endpoints produces a well-defined edge labelling.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}

/-- Symmetric relations covering all distinct pairs, each with degree at most t. -/
structure Cover (C : Fin k → V → V → Prop) (t : ℕ) : Prop where
  symm : ∀ i x y, C i x y → C i y x
  all : ∀ x y, x ≠ y → ∃ i, C i x y
  cap : ∀ i x, ∃ A : Finset V, #A ≤ t ∧ ∀ y, x ≠ y → C i x y → y ∈ A

theorem Cover.avoid [Fintype V] (g : Cover C t) (a : n ≤ Fintype.card V) :
    ¬ Forces k 1 (t+1) n := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card V by simpa using a)
  have d (x y : Fin n) (h : x ≠ y) := g.all (e x) (e y) (e.injective.ne h)
  let shade (x y : Fin n) (h : x ≠ y) :=
    if x < y then (d x y h).choose else (d y x h.symm).choose
  have b (x y : Fin n) (h : x ≠ y) : shade y x h.symm = shade x y h := by
    rcases lt_or_gt_of_ne h with w|w
    · simp [shade,w,w.not_gt]
    simp [shade,w,w.not_gt]
  let D : TopEdgeLabeling (Fin n) (Fin k) :=
    EdgeLabeling.mk (fun x y h => shade x y h) (fun x y h => b x y h)
  have u (i : Fin k) (x y) (j : (D.labelGraph i).Adj x y) :
      C i (e x) (e y) := by
    obtain ⟨h,l⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp j
    change shade x y h = i at l
    rw [← l]
    unfold shade
    split
    · exact (d x y h).choose_spec
    exact g.symm _ _ _ (d y x h.symm).choose_spec
  intro h
  obtain ⟨i,⟨f⟩⟩ := h D
  let x := f (.inl 0)
  obtain ⟨A,w,p⟩ := g.cap i (e x)
  have j (v : Fin (t+1)) : (D.labelGraph i).Adj x (f (.inr v)) :=
    f.toHom.map_rel' (by simp [completeBipartiteGraph])
  let v : Fin (t+1) → A := fun z =>
    ⟨_,p _ (e.injective.ne (j z).ne) (u _ _ _ (j z))⟩
  have inj : Function.Injective v := fun _ _ h =>
    Sum.inr.inj (f.injective (e.injective (congrArg Subtype.val h)))
  have y := Fintype.card_le_of_injective v inj
  rw [Fintype.card_fin,Fintype.card_coe] at y
  omega

theorem Cover.lower [Fintype V] (g : Cover C t) (a : 1 ≤ k) :
    Fintype.card V < R k 1 (t+1) :=
  lt_of_not_ge fun b => g.avoid b (forced a le_rfl (by omega))

#print axioms Cover.avoid
#print axioms Cover.lower
end Bounds558.Star
