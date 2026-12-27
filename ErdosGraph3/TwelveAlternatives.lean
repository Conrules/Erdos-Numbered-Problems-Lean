import ErdosGraph3.TwelveCut
import ErdosGraph3.TwelveBonus

/-!
# Two finite lower bounds near the square of order twelve

R = number c counts unlabelled copies with no order on either
vertex set. A type can be assigned to every vertex with small
per-group deficit, or a rich extra row contributes additional
copies disjoint from those living entirely on the core. The
parameters q, k, w below allow rounding with natural numbers.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e l q k b w p r : ℕ}

variable [Nonempty V]

theorem Core.regular (h : Core c U s e) (hc : Balanced c d) {τ : V → I}
    (ht : Correct U τ) (close : ∀ x, Close c U x (τ x) s b) (hw : w+b+2*e ≤ s) :
    220*s*w^5 ≤ number c := by
  have he := uniform_core hc h ht close hw
  rw [forget_labels] at he
  linarith only [he]

theorem Core.gain (h : Core c U s e) (hc : Balanced c d) (hl : s+l = d)
    (hk : k+3*e ≤ s) {x : V} (hx : x ∉ union U) (hr : Rich (profile c U x) q) :
    10*(11*d - 12*l*(l+1))*k^5 + q^3*k^3 ≤ number c := by
  have hu := h.ordinary hc hl hk
  have hv := h.bonus hc hx hr hk
  rw [forget_labels] at hv
  linarith only [hu,hv]

theorem Core.alternatives (h : Core c U s e) (hc : Balanced c d) (hl : s+l = d)
    (hq : 12*(l+1)+42*(q-1) < d) (hr : r+(l+1)+12*q ≤ d) (hp : q^2 ≤ p*r)
    (hk : k+3*e ≤ s) (hw : w+3*e+13*(l+1)+144*p ≤ s) :
    min (220*s*w^5) (10*(11*d - 12*l*(l+1))*k^5 + q^3*k^3) ≤ number c := by
  rcases h.assign (b := e+13*(l+1)+144*p) (q := q) hc (by omega) (by omega)
    (by omega) hp (by omega) (by omega) with ⟨x,hx,hr⟩|⟨τ,ht,close⟩
  · exact (min_le_right _ _).trans (h.gain hc hl hk hx hr)
  · exact (min_le_left _ _).trans (h.regular hc ht close (by omega))

theorem uniform_partition (h : Core c U d e) (hc : Balanced c d) {τ : V → I}
    (ht : Correct U τ) (close : ∀ x, Close c U x (τ x) d e) (he : 3*e ≤ d) :
    220*d*(d-3*e)^5 ≤ number c :=
  h.regular hc ht close (by omega)

#print axioms Core.alternatives
#print axioms uniform_partition
end Bounds811.Twelve
