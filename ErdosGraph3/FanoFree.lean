import ErdosGraph3.FanoSize

/-!
# A seven-layer construction avoiding K₃,₃ minus one edge

The two full rows and two full columns would each have
three common neighbors. Hence the full rows are in the
same layer, and so are the full columns. This contradicts
uniqueness of a common neighbor within each layer.
The argument works for the underlying relation as well.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open scoped Classical

variable {F : Type*} [Field F] {L : Layout F}
  {a b c u v w : Pt F}

lemma impossible (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : Link L a u) (av : Link L a v) (aw : Link L a w)
    (bu : Link L b u) (bv : Link L b v) (bw : Link L b w)
    (cu : Link L c u) (cv : Link L c v) : False := by
  have e : a.1 = b.1 := by
    by_contra ne
    exact mixed ne au bu av bv aw bw uv uw vw
  have f : u.1 = v.1 := by
    by_contra ne
    exact mixed ne au.symm av.symm bu.symm bv.symm cu.symm cv.symm ab ac bc
  exact uv (one_per_layer ab e au bu av bv f)

theorem no_hole (L : Layout F) : hole.Free (graph L) := by
  apply Avoid.free
  intro a b c u v w ab ac bc uv uw vw au av aw bu bv bw cu cv
  exact (impossible ab ac bc uv uw vw au.2 av.2 aw.2 bu.2 bv.2 bw.2 cu.2 cv.2).elim

variable [Fintype F]

theorem hole_lower (L : Layout F) :
    14*(Fintype.card F)^3 ≤ extremalNumber (7*(Fintype.card F)^2) hole + 2*Fintype.card F := by
  have v := card_edgeFinset_le_extremalNumber (no_hole L)
  rw [points,← Set.ncard_coe_finset,coe_edgeFinset] at v
  rw [← edges_exact L]
  exact Nat.add_le_add_right v _

theorem construction {p : ℕ} (prime : p.Prime) (large : 1400 < p)
    (r : p % 840 = 839) :
    14*p^3 ≤ extremalNumber (7*p^2) hole + 2*p := by
  let _ : Fact p.Prime := ⟨prime⟩
  obtain ⟨L⟩ := instantiate large r
  simpa only [ZMod.card] using hole_lower L

#print axioms impossible
#print axioms no_hole
#print axioms construction
end Bounds766.Fano
