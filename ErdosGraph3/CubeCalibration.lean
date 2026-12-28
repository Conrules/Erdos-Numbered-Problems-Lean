import ErdosGraph3.CubeThinning
import ErdosGraph3.CubeTerminal

/-!
# Backward choice of all Ramsey sizes and tolerances

The terminal dimension controls the cost of unstable inputs. At
each step the outgoing tolerance is already fixed. First choose
a finite mesh at half this tolerance, then compute the required
input size, and only then pick the input tolerance. This order
avoids any assumption about the growth of covering numbers.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {ρ r : ℝ}

/-- An estimate at one exact cardinality, uniform in the ordered
alphabet of the coordinates and in the exterior bits. -/
def Gauge.Bound (D : Gauge M) (ρ : ℝ) (N B k m : ℕ) (r : ℝ) :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {I : Finset V} {a : ArrayOf V M}
    {f : Rules V} {bad : ArrayOf V Prop},
    I.card = m → D.Layer k r I a → D.Stable ρ I a f bad →
    Blind I f → SquareFree I f →
    (∑ i ∈ I, credit N B f bad i) ≤ (8 + (k : ℝ)) * I.card

theorem Gauge.Bound.next (e : D.Bound ρ N B k m r) (hr : 0 < r) (hm : 2 ≤ m) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ t : ℝ, 0 < t ∧ D.Bound ρ N B (k+1) n t := by
  obtain ⟨c,p,hp⟩ := D.mesh (r/2) (by positivity)
  let L := needShades k c m
  let n := N * L + 2
  refine ⟨n,by unfold n; omega,r/2 / 2^n,by positivity,?_⟩
  intro V _ _ I a f bad card h s b q
  by_contra! high
  rw [Nat.cast_succ,← add_assoc] at high
  have w := many_large (M := L) (fun i (_ : i ∈ I) => credit_le N B f bad i)
    (by positivity : (0 : ℝ) ≤ 8 + k) (by rw [card]; unfold n; omega) high
  rw [← card] at h
  obtain ⟨U,u,cu,t⟩ := mesh_set hr hp h (filter_subset _ _) w
  have ui := u.trans (filter_subset _ _)
  have y (x : Finset V) :
      (∑ i ∈ U, credit N B (pin U f x) (pinBad U bad x) i) ≤ (8 + (k : ℝ)) * U.card :=
    e cu (t x) (s.pin ui x) (b.pin ui x) (q.pin ui x)
  have v := (uniform V).le y
  rw [mean_credit] at v
  have nu := card_pos.mp (show 0 < U.card by omega)
  have z := sum_lt_sum_of_nonempty nu (fun i hi => (mem_filter.mp (u hi)).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at z
  exact v.not_gt z

theorem calibrate (D : Gauge M) (hρ : 0 < ρ) (pn : 0 < N) (p : 2 ≤ B)
    (u : N * limit 0 N ≤ B) (k : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ r : ℝ, 0 < r ∧ D.Bound ρ N B k m r := by
  induction k with
  | zero =>
    refine ⟨B,p,ρ / 2^B,by positivity,?_⟩
    intro V _ _ I a f bad size l s b q
    rw [Nat.cast_zero,add_zero]
    exact s.terminal l (by positivity) (by rw [mul_div_cancel₀ _ (by positivity)]) pn u size b q
  | succ k ih =>
    obtain ⟨m,hm,r,hr,e⟩ := ih
    exact e.next hr hm

#print axioms Gauge.Bound.next
#print axioms calibrate
end Bounds86
