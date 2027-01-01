import ErdosGraph3.RamseyShapeOff

/-!
# Unequal target Ramsey numbers and finite avoidance

The off-diagonal minimum uses two named colours and exact target
sizes. Its diagonal is the Ramsey number used in Erdős 562.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

variable {d : Finset V → Bool} {a : Bool} {h : Finset (Fin n) → Bool}

variable {W₀ : Type}

lemma Off.restrict (g : Off V r k m) (e : W₀ ↪ V) : Off W₀ r k m := by
  obtain ⟨d,x,y⟩ := g
  have a : ∀ s z, Avoid d r s z → Avoid (fun E => d (E.map e)) r s z := by
    intro s z w S h f
    apply w (S.map e) (by rwa [card_map])
    intro U j l
    obtain ⟨T,u,rfl⟩ := subset_map_iff.mp j
    rw [card_map] at l
    exact f T u l
  exact ⟨_,a _ _ x,a _ _ y⟩

lemma Off.finite [Fintype V] [Fintype W₀] (g : Off V r k m)
    (w : Fintype.card W₀ ≤ Fintype.card V) : Off W₀ r k m := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le w
  exact g.restrict e

lemma Off.power (g : Off (Word n) r k m) : Off (Fin (2^n)) r k m :=
  g.finite (by simp [Word])

def Ramsey (r k m : ℕ) := sInf {n | ¬Off (Fin n) r k m}

theorem off_diag : Off (Fin n) r k k ↔ n < R r k := by
  rw [←not_le,upper]
  constructor
  · rintro ⟨d,x,y⟩ f
    obtain ⟨S,i,b,w⟩ := f d
    cases b
    · exact y S i w
    exact x S i w
  intro f
  unfold forces at f
  push Not at f
  obtain ⟨d,h⟩ := f
  exact ⟨d,fun S i => h S i true,fun S i => h S i false⟩

theorem threshold : Off (Fin n) r k m ↔ n < Ramsey r k m := by
  have e : {n | ¬Off (Fin n) r k m}.Nonempty := by
    refine ⟨R r (max k m),fun h => ?_⟩
    exact (lt_irrefl _) (off_diag.mp (h.weaken (le_max_left _ _) (le_max_right _ _)))
  constructor
  · intro g
    by_contra! a
    have b : ¬Off (Fin (Ramsey r k m)) r k m := Nat.sInf_mem e
    exact b (g.finite (by simpa using a))
  intro g
  by_contra h
  exact g.not_ge (Nat.sInf_le (s := {n | ¬Off (Fin n) r k m}) h)

theorem diagonal (r k : ℕ) : Ramsey r k k = R r k := by
  apply le_antisymm <;> apply le_of_not_gt
  · intro i
    exact (lt_irrefl _) (off_diag.mp (threshold.mpr i))
  intro i
  exact (lt_irrefl _) (threshold.mp (off_diag.mpr i))

lemma predecessor (p : 0 < k) (q : 0 < m) (r : ℕ) :
    Off (Fin (Ramsey r k m - 1)) r k m := by
  have v : Off (Fin 0) r k m := (off_diag.mpr
    ((lt_min p q).trans_le (size_le r (min k m)))).weaken (min_le_left _ _) (min_le_right _ _)
  have := threshold.mp v
  apply threshold.mpr
  omega

#print axioms off_diag
#print axioms threshold
#print axioms diagonal
#print axioms predecessor
end Bounds562.Step
