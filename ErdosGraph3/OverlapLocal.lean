import ErdosGraph3.OverlapRoom
import ErdosGraph3.SizeNeighbour
import ErdosGraph3.SizePrune

/-!
# Packing one red neighbourhood

Above the first greedy threshold, the size estimate and the red degree
moment give the inputs of LocalScale. No global codegree bound is
required. Inside a red neighbourhood, the H₅ exclusion gives the bound
one off the diagonal.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

namespace LocalScale
variable {X p r K n : ℝ} {d t : ℕ} (h : LocalScale X p r K d)
include h

lemma local_size {F : ℝ} (fn : 0 ≤ F) (red : X ≤ 3*d*F) (sz : F ≤ 2*n) :
    X ≤ 6*p^2*n := by
  linarith only [red,mul_le_mul_of_nonneg_right h.degree fn,mul_le_mul_of_nonneg_left sz
    (sq_nonneg p)]

lemma local_degree {F L : ℝ} (fp : 0 < F) (red : X ≤ 3*d*F) (moment : F*L^2 ≤ 12*X) :
    L ≤ 6*p := by
  have u : L^2 ≤ 36*p^2 := by
    apply le_of_mul_le_mul_left _ fp
    linarith only [moment,red,mul_le_mul_of_nonneg_right h.degree fp.le]
  nlinarith only [u,h.pp]

theorem local_pack {V : Type} {W : Type*} {T : Finset W}
    {G : SimpleGraph V} {H : SimpleGraph W} {B : Finset V}
    (no : ¬ H5 ⊑ G) {x : V} (adj : ∀ z ∈ B, G.Adj x z)
    (bn : (#B:ℝ) = n) (b : X ≤ 6*p^2*n) (un : n ≤ X) (np : 0 < n)
    (red : ∀ v ∈ B, (deg G B v:ℝ) ≤ 6*p) (sz : 768*(#T:ℝ) ≤ n)
    (low : LightOrder H T d K) : Fits H G T B := by
  have pp := h.pp
  have a := h.capacity b un np sz
  have spread : (6*p)^2 ≤ n*2 :=
    (le_mul_of_one_le_left (sq_nonneg _) h.reserve).trans a.square
  apply pack_linear (host_of_pairs bn np (by positivity) red spread (k := 1)
    zero_le_one (by norm_num) ?_) a low le_rfl
  intro v hv z hz ne
  exact_mod_cast red_pair_inside no adj v hv z hz ne

end LocalScale

#print axioms LocalScale.local_pack
end Bounds567.Packing
