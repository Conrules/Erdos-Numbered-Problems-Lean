import ErdosGraph3.BridgeBounds

/-!
# When a high-degree centre has a large common neighbourhood

Place the exceptional part on an independent subset of common neighbours.
The remaining core has bounded degree and fits by positive-fraction packing
in the untouched half. This removes the original maximum-degree hypothesis
in this branch.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}
variable [Fintype V] [Fintype W] {p r L β : ℝ}

theorem high_pair [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (no : ¬ H5 ⊑ G)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (scale : LocalScale N p r ((d:ℝ)*L) d) (big : 4*(d:ℝ) ≤ p^2) (lp : 0 < L)
    (far : N < 3*d*F) (high : F ≤ 2*deg G S x) (lx : load G x ≤ 8*N)
    (ne : z ≠ x) (i : I ⊆ near G S x) (zi : ∀ y ∈ I, G.Adj z y)
    (lg : 12*N < (#I)^2) (vol : 4*(#H.edgeFinset:ℝ) ≤ (#I:ℝ)*L) :
    Fits H G (core H N F) S := by
  let A := core H N F
  let E := exceptional H A L
  have nI : 3 ≤ #I := by
    by_contra! e
    have a := Nat.pow_le_pow_left (show #I ≤ 2 by omega) 2
    omega
  have xi : ∀ y ∈ I, G.Adj x y := fun _ hy => (mem_near.mp (i hy)).2
  have dp : 0 < deg G S x := lt_of_lt_of_le (by omega : 0 < #I) (card_le_card i)
  obtain ⟨B,sub,b,k,moment,g⟩ := local_cut eq lx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) (show #(near G S x) = deg G S x from rfl) dp
  have xb : ∀ y ∈ B, G.Adj x y := fun _ hy => (mem_near.mp (sub hy)).2
  have zb : z ∉ B := fun h => centre_out pos lx i zi lg (sub h)
  obtain ⟨U,ui,us,C,cb,cs,cross⟩ :=
    separate no ne nI xi zi xb zb (exceptional_size H lp A vol)
  have ind := common_independent no ne nI xi zi
  apply glue_independent (ui.trans (i.trans near_subset)) (cb.trans (sub.trans near_subset))
    cross (fun a ha v hv => ind a (ui ha) v (ui hv)) (show #E ≤ #U from us.ge)
  have sz : 768*#(A \ E) ≤ #C := by
    have z : 6144*#A ≤ F := small_core H pos edges F
    have a : #(A \ E) ≤ #A := card_le_card sdiff_subset
    omega
  obtain ⟨room,lim⟩ := twice_scale far high moment (b := #C) (by omega) scale.pp big
  have bound (v : V) (hv : v ∈ C) : (deg G C v:ℝ) ≤ 6*p :=
    (Nat.cast_le.mpr ((deg_mono G cb v).trans (g v (cb hv)))).trans lim
  have cp : (0:ℝ) < #C := by exact_mod_cast (show 0 < #C by omega)
  exact scale.local_pack no (x := x) (fun _ hv => xb _ (cb hv))
    rfl room (by exact_mod_cast (card_le_univ C).trans_eq eq) cp bound
    (by exact_mod_cast sz) ((few_of_degree lp.le (after_exceptional H A L) d).order
      (low.restrict (subset_univ _)))

#print axioms high_pair
end Bounds567.Packing
