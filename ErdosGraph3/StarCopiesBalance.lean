import ErdosGraph3.StarCopiesMix

/-!
# Balanced splitting without dummy positions

Split a list into halves of sizes floor(s/2) and ceil(s/2).
Any cross or self test now uses at most n+1 positions even
with repeated leaf types. Count one charge per internal node.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

theorem Suite.induct (t : Suite μ S F n L b H) (h : 0 < q) (v : 0 < b)
    (y : price q n L b R ≤ H) (d : 1 ≤ E.card) (k : E.card ≤ 2^m) :
    mass μ S F E b (radius q m b) ≤ (E.card-1:ℝ)*(4*exp (-margin n R)) := by
  induction m generalizing E with
  | zero =>
    have j : E.card = 1 := le_antisymm k d
    rw [singleton_mass μ S F j (room h v.le 0),j]
    simp
  | succ m ih =>
    by_cases j : E.card = 1
    · rw [singleton_mass μ S F j (room h v.le _),j]
      simp
    rw [pow_succ] at k
    have z := (card_le_univ E).trans t.size.le
    obtain ⟨A,l,f⟩ := exists_subset_card_eq (show E.card/2 ≤ E.card by omega)
    let B := E \ A
    have e : B.card = E.card-A.card := card_sdiff_of_subset l
    have c : Disjoint A B := disjoint_sdiff_self_right
    have u : A ∪ B = E := union_sdiff_of_subset l
    have p := ih (E := A) (by omega) (by omega)
    have r := ih (E := B) (by omega) (by omega)
    have b₁ := t.mix h v y c (by omega) (by omega) m
    rw [u] at b₁
    have b₂ : (A.card:ℝ)+B.card = E.card := by
      exact_mod_cast (show A.card+B.card = E.card by omega)
    refine b₁.trans ((add_le_add (add_le_add p r) le_rfl).trans ?_)
    rw [←b₂]
    exact le_of_eq (by ring)

#print axioms Suite.induct
end Bounds562.Star.Copies
