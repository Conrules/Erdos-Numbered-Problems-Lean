import ErdosGraph3.BipartiteUpper
import ErdosGraph3.BipartiteTensor

/-!
# Certified intervals for the least forcing order

For k=5 and K(2,3) the endpoints here are 51 and 55.
The lower bound uses the two-block finite-field table, the
upper bound uses the extremal theorem on 55 vertices.
These results leave the exact value open.
-/

namespace Bounds558
open SimpleGraph
open scoped Classical
variable {k r L U p a b q : ℕ}

def Bracket (k r L U : ℕ) : Prop :=
  ∃ R : ℕ, IsLeast {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k),
    ∃ i, completeBipartiteGraph (Fin 2) (Fin r) ⊑ C.labelGraph i} R ∧ L ≤ R ∧ R ≤ U

theorem bracket (lo : ∀ {N}, Forces k 2 r N → L ≤ N) (up : Forces k 2 r U) :
    Bracket k r L U := by
  have e : ∃ n, Forces k 2 r n := ⟨U,up⟩
  exact ⟨Nat.find e,⟨Nat.find_spec e,fun _ h => Nat.find_min' e h⟩,
    lo (Nat.find_spec e),Nat.find_min' e up⟩

theorem erdos558_four_range : Bracket 4 3 33 36 := by
  refine bracket ?_ (upper (k := 4) (t := 2) (by decide) (by decide) (by decide))
  intro N h
  exact same_bound (a := 2) (b := 1) (t := 2) (by decide : Nat.Prime 2)
    (by decide) rfl h

theorem erdos558_five_range : Bracket 5 3 51 55 :=
  bracket erdos558_five_51 erdos558_five_upper

theorem erdos558_seven_range : Bracket 7 3 99 105 :=
  bracket erdos558_seven (upper (k := 7) (t := 2) (by decide) (by decide) (by decide))

theorem erdos558_nine_range : Bracket 9 3 163 171 :=
  bracket erdos558_nine (upper (k := 9) (t := 2) (by decide) (by decide) (by decide))

theorem odd_range (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0) (hq : q = p^a)
    (large : 3 < q) : Bracket q 3 (2*q^2+1) (2*q^2+q) :=
  bracket (odd_bound hp odd ha hq large) (upper large le_rfl (by omega))

theorem mixed_range (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (large : 3 < p^a) (sm : 2*p^b < p^a) :
    Bracket (p^a) (2*p^b+1) (2*p^b*(p^a)^2+1) (2*p^b*(p^a)^2+p^a) := by
  have u : 3 < p^(a+b) :=
    large.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_add_right a b))
  have v : 0 < p^b := pow_pos hp.pos _
  exact bracket (mixed_bound hp odd ha rfl u) (upper large (by omega) sm)

#print axioms erdos558_four_range
#print axioms erdos558_five_range
#print axioms odd_range
#print axioms mixed_range
end Bounds558
