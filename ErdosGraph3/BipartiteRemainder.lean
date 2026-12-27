import ErdosGraph3.BipartiteCoprime

/-!
# Restricting the unbordered equations to the low vertices

The full residual R vanishes off the low block. Since R commutes
with the adjacency matrix, its restriction E satisfies both
BE = EB and YE = 0. The row and column indices here are subtypes.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t b : ℕ} {H : Finset V}

def raw (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) : Matrix V V ℚ :=
  (residue G m t).submatrix some some

def blockB (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Matrix ↥(Hᶜ) ↥(Hᶜ) ℚ := (G.adjMatrix ℚ).submatrix Subtype.val Subtype.val

def blockY (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :
    Matrix ↥H ↥(Hᶜ) ℚ := (G.adjMatrix ℚ).submatrix Subtype.val Subtype.val

def blockE (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (H : Finset V) :
    Matrix ↥(Hᶜ) ↥(Hᶜ) ℚ := (raw G m t).submatrix Subtype.val Subtype.val

theorem raw_swap (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (i j : V) :
    raw G m t j i = raw G m t i j :=
  congrArg (fun A : Matrix (Option V) (Option V) ℚ => A (some i) (some j))
    (residue_symm G m t)

namespace Frame
variable (w : Frame G m t b H)
include w

local notation "R" => raw G m t
local notation "A" => G.adjMatrix ℚ

theorem off {i : V} (a : i ∈ H) (j : V) : R i j = 0 := by
  simp [raw,residue,w.saturated a,w.drop_eq,a]

theorem raw_comm : A*R = R*A := by
  have c : border G m t b * residue G m t = residue G m t * border G m t b := by
    have h := w.regular
    rw [eq_sub_of_add_eq' h.square,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
      Matrix.smul_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,h.jx,h.xj,mul_assoc]
  ext i j
  have u := congrArg (fun M : Matrix (Option V) (Option V) ℚ => M (some i) (some j)) c
  simpa only [Matrix.mul_apply,Fintype.sum_option,border,residue,raw,submatrix_apply,
    Matrix.of_apply,zero_mul,mul_zero,zero_add] using u

omit [DecidableRel G.Adj] w in
theorem sum_restrict {f : V → ℚ} (a : ∀ i ∈ H, f i = 0) :
    ∑ i : ↥(Hᶜ), f i = ∑ i, f i := by
  rw [← sum_subtype Hᶜ (fun _ => Iff.rfl),← sum_add_sum_compl H,sum_eq_zero a,zero_add]

theorem be : blockB G H * blockE G m t H = blockE G m t H * blockB G H := by
  ext i j
  change ∑ k : ↥(Hᶜ), A i k * R k j = ∑ k : ↥(Hᶜ), R i k * A k j
  rw [sum_restrict (H := H) (f := fun k => A i k * R k j) (fun k hk => by rw [w.off hk,mul_zero]),
    sum_restrict (H := H) (f := fun k => R i k * A k j) (fun k hk => by
      rw [raw_swap G m t k,w.off hk,zero_mul]),
    ← Matrix.mul_apply,← Matrix.mul_apply,w.raw_comm]

theorem ye : blockY G H * blockE G m t H = 0 := by
  ext i j
  change ∑ k : ↥(Hᶜ), A i k * R k j = 0
  rw [sum_restrict (H := H) (f := fun k => A i k * R k j) (fun k hk => by rw [w.off hk,mul_zero]),
    ← Matrix.mul_apply,w.raw_comm,Matrix.mul_apply]
  simp [w.off i.property]

theorem e_vanish (i : ↥(Hᶜ)) : ∑ j, blockE G m t H i j = 0 := by
  change ∑ j : ↥(Hᶜ), R i j = 0
  rw [sum_restrict (H := H) (f := fun j => R i j) (fun j hj => by rw [raw_swap G m t j,w.off hj])]
  have u := w.residue_vanish (some i)
  rw [Fintype.sum_option,show residue G m t (some i) none = 0 by rfl,zero_add] at u
  exact u

theorem e_ne : blockE G m t H ≠ 0 := by
  intro z
  apply w.nonzero
  ext i j
  by_cases u : i ∈ H
  · exact w.support u j
  by_cases v : j ∈ H
  · rw [rem_swap,w.support v]
    rfl
  have a : R i j = 0 := congrArg (fun M : Matrix ↥(Hᶜ) ↥(Hᶜ) ℚ =>
    M ⟨i,mem_compl.mpr u⟩ ⟨j,mem_compl.mpr v⟩) z
  change rem G m t i j = 0
  change (lack G m t i j:ℚ) - drop G m t i * (drop G m t j:ℚ) = 0 at a
  rw [sub_eq_zero] at a
  rw [rem,Matrix.of_apply,sub_eq_zero]
  exact_mod_cast (show lack G m t i j = drop G m t i * drop G m t j by exact_mod_cast a)

end Frame
#print axioms Frame.be
#print axioms Frame.ye
#print axioms Frame.e_ne
end Bounds558.Extremal
