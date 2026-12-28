import ErdosGraph3.BridgeRegular

/-!
# Retaining three quarters of the host

Use a larger load cutoff than in the two-stage greedy argument. The
extra quarter of the host pays for regularization. A centre of low load
cannot have large codegree with any adjacent vertex.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

variable [Fintype V]

lemma cut_load (eq : Fintype.card V = N) (pos : 0 < N) (no : ¬ H5 ⊑ G) :
    ∃ S : Finset V, 3*N ≤ 4*#S ∧ (∀ x ∈ S, load G x ≤ 8*N) ∧
      ∃ x ∈ S, ∀ y ∈ S, deg G S y ≤ deg G S x := by
  let S := univ.filter (fun x => load G x ≤ 8*N)
  let T := univ.filter (fun x => ¬ load G x ≤ 8*N)
  have e : #S + #T = N := (card_filter_add_card_filter_not _).trans (card_univ.trans eq)
  have t : #T * (8*N) ≤ 2*N^2 := by
    calc
      _ = ∑ _x ∈ T, 8*N := by simp
      _ ≤ ∑ x ∈ T, load G x := sum_le_sum fun _ hx => (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ _ := (subcount _).trans (by rw [← eq]; exact total_load no)
  have l : 4*#T ≤ N := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [t]
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hi⟩ := exists_max_image S (deg G S) ne
  exact ⟨S,by omega,fun _ h => (mem_filter.mp h).2,x,hx,hi⟩

lemma narrow_adjacent (pos : 0 < N) (low : load G x ≤ 8*N)
    (adj : ∀ y ∈ U, G.Adj x y) (hz : z ∈ U) : (deg G U z)^2 ≤ 12*N := by
  have a := (single_le_sum (f := fun y => deg G U y * (deg G U y - 1))
    (fun _ _ => Nat.zero_le _) hz).trans ((local_load adj).trans low)
  simpa using local_sq (show 1 ≤ N by omega) (t := deg G U z) (by simpa using a)

lemma local_cut (eq : Fintype.card V = N) {x : V} (low : load G x ≤ 8 * N)
    (U : Finset V) (hu : ∀ y ∈ U, G.Adj x y) (size : #U = D) (pos : 0 < D) :
    ∃ B ⊆ U, D ≤ 2 * #B ∧ ∃ L : ℕ, D * L^2 ≤ 24*N ∧ ∀ y ∈ B, deg G B y ≤ L := by
  let f (y : V) := D * (deg G U y * (deg G U y - 1))
  let B := U.filter (fun y => f y ≤ 16*N)
  have sz : D ≤ 2 * #B := by
    have p := Nat.mul_le_mul_left D ((local_load hu).trans low)
    have h := prune U f (16*N) (by
      unfold f
      rw [← Finset.mul_sum, size]
      nlinarith)
    rwa [size] at h
  obtain ⟨y,hy,hmax⟩ := exists_max_image B (deg G U) (card_pos.mp (by omega))
  have sub : B ⊆ U := filter_subset _ _
  have small : D ≤ N := by rw [← size, ← eq]; exact card_le_univ _
  exact ⟨B,sub,sz,deg G U y,by
    have a : D * (deg G U y * (deg G U y - 1)) ≤ 16*N := (mem_filter.mp hy).2
    have b := local_sq (N := 2*N) (by omega : D ≤ 2*N) (t := deg G U y) (by omega)
    omega,
    fun z hz => (deg_mono G sub z).trans (hmax z hz)⟩

#print axioms cut_load
#print axioms narrow_adjacent
#print axioms local_cut
end Bounds567.Packing
