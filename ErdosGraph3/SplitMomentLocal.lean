import ErdosGraph3.SplitMomentErrors

/-!
# Checking the two kinds of paths by local deletion

A short path uses one-sided local tests up to order three.
A longer path needs only pair tests, with a bound on the sum
of the logarithmic costs of the discarded triples.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Bounds562.Star Bounds562.Star.Delete Split

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L D E δ θ η p ε : ℝ} {N : Net S}

def Short (w : S → ℝ) (N : Net S) (d t : ℝ) :=
  ∃ (z : Layout w N) (l a r m e : ℝ),
    Triples z.A z.U z.T z.G z.W l a r m e ∧
    r^(z.U.card+z.T.card) ≤ exp d ∧ midCost z.T.card a m ≤ t/40 ∧
    fineCost z.U.card z.T.card l a m e ≤ t/40

def Long (w : S → ℝ) (N : Net S) (d D t : ℝ) :=
  ∃ (z : Layout w N) (l a r e : ℝ),
    Pairs z.A z.U z.G l r e ∧ Simple z.T 3 z.W a ∧
    r^z.U.card ≤ exp d ∧ graphCost z.U.card l e ≤ t/40 ∧ z.T.card*a ≤ D

theorem Short.mass (h : Short w N δ θ) : N.mass w ≤ exp (δ+θ/20) := by
  obtain ⟨z,l,a,r,m,e,t,u,f,g⟩ := h
  exact (z.bound t.graph.simple t.simple).trans
    ((precise_plain t).trans (precise_errors t.graph.mult u f g))

theorem Long.mass (h : Long w N δ D θ) : N.mass w ≤ exp (δ+D+θ/40) := by
  obtain ⟨z,l,a,r,e,t,s,u,f,g⟩ := h
  exact (z.bound t.simple s).trans
    ((coarse_plain t s).trans (coarse_errors t.mult u f g))

structure LocalTests (w : S → ℝ) (N : Net S) (L D δ θ : ℝ) : Prop where
  cap : N.Cap L
  outside : ∑ s, w s ≤ exp L
  short : ∀ u : List Bool, (2:ℝ)^u.length ≤ (40*D/θ)^4 →
    Short w (N.copy u) (2^u.length*δ) θ
  long : ∀ u : List Bool, (2:ℝ)^u.length ≤ (1+14*L/θ)^4 →
    Long w (N.copy u) (2^u.length*δ) (2^u.length*D) θ

theorem LocalTests.precise (h : LocalTests w N L D δ θ) : N.Precise w D δ θ :=
  fun u g => (h.short u g).mass

theorem LocalTests.coarse (h : LocalTests w N L D δ θ) : N.Coarse w L D δ θ := by
  intro u g
  rw [mul_add]
  exact (h.long u g).mass

theorem LocalTests.upper (h : LocalTests w N L D δ θ)
    (pw : ∀ s, 0 ≤ w s) (d : 0 ≤ δ) (j : 0 < θ) :
    N.total w ≤ exp (3*δ+θ) :=
  Net.estimate pw h.outside h.cap j d h.precise h.coarse

#print axioms Short.mass
#print axioms Long.mass
#print axioms LocalTests.upper
end Bounds562.Cubic
