import ErdosGraph3.SizeGreedy
import ErdosGraph3.SizeMoment

/-!
# Separating high target degrees

Embed the high target degrees in a sparse part of the red graph. The
remaining vertices can use any of the first-level vertices. Thresholds are
scaled by the maximum red degree D on this first set.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype W] {N D d : ℕ}

def core (H : SimpleGraph W) (N D : ℕ) : Finset W :=
  univ.filter (fun x => N < 3 * D * deg H univ x)

lemma core_volume (H : SimpleGraph W) [DecidableRel H.Adj] (N D : ℕ) :
    #(core H N D) * N ≤ 6 * D * #H.edgeFinset := by
  have h : #(core H N D) * N ≤ 3 * D * (2 * #H.edgeFinset) := by
    calc
      _ = ∑ _x ∈ core H N D, N := by simp
      _ ≤ ∑ x ∈ core H N D, 3 * D * deg H univ x :=
        sum_le_sum (fun _ hx => le_of_lt (mem_filter.mp hx).2)
      _ ≤ ∑ x, 3 * D * deg H univ x := subcount _
      _ = _ := by rw [← Finset.mul_sum, deg_sum]
  linarith only [h]

lemma core_size (H : SimpleGraph W) [DecidableRel H.Adj]
    (pos : 0 < N) (edges : 36 * #H.edgeFinset ≤ N) (D : ℕ) :
    6 * #(core H N D) ≤ D := by
  have h := core_volume H N D
  apply le_of_mul_le_mul_right _ pos
  nlinarith [Nat.mul_le_mul_left D edges]

variable {H : SimpleGraph W} {G : SimpleGraph V} {S : Finset V}

lemma core_extend (sz : N ≤ 2 * #S) (order : 6 * Fintype.card W ≤ N)
    (red : ∀ x ∈ S, deg G S x ≤ D) (emb : Fits H G (core H N D) S) :
    H ⊑ Gᶜ := by
  apply Fits.copy (B := S)
  apply emb.extend (subset_univ _) red
  intro T _ ht ne
  obtain ⟨x,hx,lo⟩ := not_subset.mp (show ¬ T ⊆ core H N D from
    fun e => ne (Subset.antisymm e ht))
  refine ⟨x,hx,lo,?_⟩
  have h : 3 * D * deg H univ x ≤ N := le_of_not_gt (by
    intro v
    exact lo (mem_filter.mpr ⟨mem_univ _,v⟩))
  have s := card_le_univ T
  have q := Nat.mul_le_mul_right D (deg_mono H (subset_univ T) x)
  nlinarith

omit [Fintype W] in
lemma Degenerate.restrict {A : Finset W} (h : Degenerate H A d) {T : Finset W}
    (t : T ⊆ A) : Degenerate H T d :=
  fun _ s => h _ (s.trans t)

lemma compare_degrees {L : ℕ} (q : 2916 * d^5 ≤ N^2)
    (red : N < 3 * d * D) (localBound : D * L^2 ≤ 12 * N) : 3 * d * L < D := by
  by_contra! e
  have b : D^3 ≤ 108 * d^2 * N := by
    calc
      _ = D * D^2 := by ring
      _ ≤ D * (3 * d * L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
      _ = 9 * d^2 * (D * L^2) := by ring
      _ ≤ 9 * d^2 * (12 * N) := Nat.mul_le_mul_left _ localBound
      _ = _ := by ring
  have bad : N^3 < N^3 := by
    calc
      _ < (3 * d * D)^3 := Nat.pow_lt_pow_left red (by decide)
      _ = 27 * d^3 * D^3 := by ring
      _ ≤ 27 * d^3 * (108 * d^2 * N) := Nat.mul_le_mul_left _ b
      _ = 2916 * d^5 * N := by ring
      _ ≤ N^2 * N := Nat.mul_le_mul_right _ q
      _ = _ := by ring
  exact lt_irrefl _ bad

#print axioms core_size
#print axioms core_extend
#print axioms compare_degrees
end Bounds567
