import ErdosGraph3.PiecesFiveOuter

/-!
# The H₅ branch under the clique hypothesis of Erdős 568

The constant 2⁸⁰ is before taking the eighth root. For fixed c
this gives exponent 9/8 against all targets. The proof is
conditional on R(H₅,Kₜ) ≤ c t². See PiecesTwoTests for
K₃,₃ and Q₃ and RareIterLinear for an unconditional H₅ result.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

open Packing Packing.Rare Five

variable {V : Type} {W : Type*} [Fintype V] [Fintype W] {N c m : ℕ}

theorem erdos_568_h5 (q : Quadratic H5 c) (cp : 0 < c)
    (R : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (mp : 0 < m) (count : #H.edgeFinset ≤ m)
    (active : ∀ x, ∃ y, H.Adj x y)
    (bound : 2^80*c^4*m^9 ≤ N^8) : H5 ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have edges := Five.order_bound cp mp bound
  have np : 0 < N := by omega
  obtain ⟨A,sz,loads,x,hx,red,alt⟩ :=
    Packing.Rare.partition eq np no (threshold_pos cp mp np)
  have u := size_no_isolates H active
  apply core_extend (by omega : N/4 ≤ 2*#A) (by omega : 6*Fintype.card W ≤ N/4) red
  exact outer q eq no count cp mp np bound sz (loads x hx) rfl alt

#print axioms erdos_568_h5
end Bounds568
