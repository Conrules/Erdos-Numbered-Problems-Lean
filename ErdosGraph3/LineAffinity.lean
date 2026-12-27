import ErdosGraph3.LineColour

/-!
# A nonnegative square after exchanging the tips

Averaging the product pattern over both tips before integrating
the vertex pair gives an entrywise nonnegative kernel, bounded by
one. This allows the density to be replaced by its support at
an additive cost of at most the mean deficit.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V}
  {r : ℝ} {W : Density C} (B : Screen C r W)

theorem affinity_eq (y z : V) :
    C.star (fun x u v => B.pair x u v y * B.pair x u v z) = B.affinity y z := by
  apply C.a.congr
  intro x
  rw [signal,← (C.step x).expand_sq]
  exact (C.step x).jcongr fun u v => by simp only [pair]; ring

theorem exchange (H : V → V → ℝ) :
    C.star (fun x u v => C.form H (B.pair x u v)) =
      C.a.J (fun y z => H y z * B.affinity y z) := by
  unfold Chain.form
  rw [C.star_cross]
  apply C.a.jcongr
  intro y z
  rw [C.star_left,B.affinity_eq]

theorem total_affinity : C.a.J B.affinity = B.spread := by
  have e := B.exchange (fun _ _ => 1)
  simp only [one_mul] at e
  rw [← e]
  apply C.star_eq
  intro x u v
  simpa only [Chain.form,one_mul,bias] using C.a.expand_sq (B.pair x u v)

theorem affinity_domination (y z : V) :
    r*(W.K y z * B.affinity y z) ≤ B.affinity y z + B.D y z := by
  obtain ⟨lo,hi⟩ := B.affinity_range y z
  have h := mul_le_mul_of_nonneg_right (B.hi y z) lo
  have k := mul_le_mul_of_nonneg_left hi (B.D_lo y z)
  unfold D at k ⊢
  linarith only [h,k]

theorem via_support :
    r * C.star (fun x u v => C.form W.K (B.pair x u v)) ≤ B.spread + B.δ := by
  have b := C.a.jmono B.affinity_domination
  rw [Law.jleft,Law.jadd,B.total_affinity] at b
  rw [B.exchange]
  exact b

theorem star_diagonal :
    C.star (fun x u v => C.a.E (fun y => B.pair x u v y ^ 2)) = 1-B.s := by
  simp_rw [B.pair_sq]
  change C.star (fun x _ _ => C.a.E (B.alive x)) = _
  simp_rw [B.alive_row]
  rw [C.star_root,Law.sub,Law.const,B.mean_size]

end Screen

#print axioms Screen.affinity_eq
#print axioms Screen.exchange
#print axioms Screen.total_affinity
#print axioms Screen.via_support
#print axioms Screen.star_diagonal
end Bounds934
