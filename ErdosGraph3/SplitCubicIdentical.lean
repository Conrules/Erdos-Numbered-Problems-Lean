import ErdosGraph3.SplitCubicPermute

/-!
# Permutation invariance on both sides of the triangle argument

If the repeated variable is outside the triangle, permutation
invariance holds after integration. If that variable belongs to
the common row space, each column Gram matrix is unchanged.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {H : Type} [Fintype H]

def iid (β : H → ℝ) (u : I → H) := ∏ i, β (u i)

def side (μ : X → ℝ) (A : H → X → ℝ) (u : I → H) (x : X) :=
  μ x * ∏ i, A (u i) x

variable {L : Type} [Fintype L] [DecidableEq L]

def across (g : I ↪ L) (U : X → Y → ℝ) (V : H → X → Y → ℝ) : Switch (L → H) X Y I where
  U _ := U
  V u i := V (u (g i))

def arm (g : I ↪ L) (V : S → H → Y → ℝ) : Switch S (L → H) Y I where
  U _ _ _ := 1
  V s i u y := V s (u (g i)) y

omit [Fintype X] [Fintype H] [DecidableEq I] in
theorem side_eq (μ : X → ℝ) (A : H → X → ℝ) (p : Equiv.Perm I) (u : I → H) :
    side μ A (reorder p u) = side μ A u := by
  funext x
  exact congrArg (μ x * ·) (products p u (fun h => A h x))

omit [Fintype L] [DecidableEq L] [Fintype H] in
theorem select_move {D J : Finset I} {p : Equiv.Perm I} (k : ∀ i, p i ∈ D ↔ i ∈ J)
    (g : I ↪ L) {r : Equiv.Perm L} (e : ∀ i, r (g i) = g (p i)) (u : L → H) (f : H → ℝ) :
    ∏ i, part D i (f (reorder r u (g i))) = ∏ i, part J i (f (u (g i))) := by
  symm
  exact Fintype.prod_equiv p _ _ fun i => by rw [← e,apply_move]; simp only [part,k]

theorem flat (g : I ↪ L) (β : H → ℝ) (μ : X → ℝ) (ν : Y → ℝ) (A : H → X → ℝ)
    (B : H → Y → ℝ) (U : X → Y → ℝ) (V : H → X → Y → ℝ) (J : Finset I) :
    (across g U V).Flat (iid β) (side μ A) (side ν B) (family J) J := by
  intro D h
  obtain ⟨p,k⟩ := matching h
  obtain ⟨r,q⟩ := Equiv.Perm.exists_extending_pair g (g ∘ p) g.injective
    (g.injective.comp p.injective)
  apply le_of_eq
  apply Fintype.sum_equiv (reorder r)
  intro u
  have e : (across g U V).mask D (reorder r u) = (across g U V).mask J u := by
    funext x y
    exact congrArg (U x y * ·) (select_move k g q u (fun h => V h x y))
  rw [e,side_eq,side_eq,show iid β (reorder r u) = iid β u from products r u β]

omit [Fintype S] [Fintype Y] in
theorem fixed (g : I ↪ L) (β : S → H → ℝ) (ν : S → Y → ℝ) (V : S → H → Y → ℝ) (J : Finset I) :
    (arm g V).Fixed (fun s => iid (β s)) ν (family J) J := by
  intro s D h
  obtain ⟨p,k⟩ := matching h
  obtain ⟨r,q⟩ := Equiv.Perm.exists_extending_pair g (g ∘ p) g.injective
    (g.injective.comp p.injective)
  apply col_reindex (reorder r) (fun u => products r u (β s))
  intro u
  funext y
  exact congrArg ((1:ℝ) * ·) (select_move k g q u (fun h => V s h y))

#print axioms flat
#print axioms fixed
end Bounds562.Cubic
