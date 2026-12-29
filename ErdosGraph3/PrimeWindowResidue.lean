import ErdosGraph3.PrimeWindowDetect
import ErdosGraph3.PrimeWindowAtoms
import ErdosGraph3.PrimeWindowPrimes

/-!
# Fixed logarithmic windows in each reduced residue class

Use the continuation of the pole-subtracted von Mangoldt
series from Mathlib, and remove higher prime powers using the
summable envelope. The pole has positive residue 1/φ(q).
Consequently every sufficiently far translate of a fixed open
interval on the logarithmic scale contains the log of a prime
in the designated class.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

open ArithmeticFunction.vonMangoldt

variable {q : ℕ} {a : ZMod q} {T u x d η : ℝ}

variable [NeZero q]

def regularPart (a : ZMod q) (d t : ℝ) :=
  LFunctionResidueClassAux a (1+z (max d 0) t) - tail a d t

lemma regular_cont (a : ZMod q) : Continuous (Function.uncurry (regularPart a)) := by
  have p : Continuous (fun b : ℝ × ℝ => 1+z (max b.1 0) b.2) := by
    unfold z
    fun_prop
  have h := (continuousOn_LFunctionResidueClassAux a).comp_continuous p (by
    intro b
    change 1 ≤ (1+z (max b.1 0) b.2).re
    simp)
  exact h.sub (tail_cont a)

lemma expansion_ap (ha : IsUnit a) :
    Expansion (primeSeries a) (regularPart a) (q.totient:ℝ)⁻¹ := by
  intro d hd t
  rw [primeSeries,regularPart,max_eq_left hd.le,
    eqOn_LFunctionResidueClassAux ha (show 1+z d t ∈ {s : ℂ | 1 < s.re} from one_lt hd t)]
  simp only [add_sub_cancel_left,div_eq_mul_inv,Complex.ofReal_inv,Complex.ofReal_natCast,pole]
  unfold fullSum
  abel

theorem prime_log (ha : IsUnit a) (h : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p:ZMod q) = a ∧ |x-log p| < η := by
  have v : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have c : 0 < (q.totient:ℝ)⁻¹ := by positivity
  filter_upwards [detect c (regular_cont a) (expansion_ap ha) (cost_pos h)] with x s
  obtain ⟨d,T,hd,ht,e⟩ := s
  obtain ⟨n,b,u⟩ := atom (y := fun n => log n) (weight_nonneg a d) (weight_sum a hd)
    (prime_sum a hd) ht.le h e
  exact ⟨n,(positive_prime b).1,(positive_prime b).2,u⟩

#print axioms regular_cont
#print axioms expansion_ap
#print axioms prime_log
end Bounds766.PrimeWindow
