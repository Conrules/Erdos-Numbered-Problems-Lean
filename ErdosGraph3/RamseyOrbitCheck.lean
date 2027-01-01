import ErdosGraph3.RamseyOrbitRules

/-!
# Certificates from representatives only

A witness minor of a representative lifts to the original tree
with its size, gap and colour all unchanged. No completeness of
the search over deletion sequences is required.
-/

noncomputable section
namespace Bounds562.Step.Orbit
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

def test (a : Bool) (f : Shape → Bool) (r m d : ℕ) (b : Bool) :=
  (trees a (m-1)).all (passes f b d (m-(r+1)))

theorem certify (c : Stable a f) (g : r < m) (w : test a f r m i b) :
    Cert (by_shape f) r m i b := by
  intro t h k v
  obtain ⟨p,x,e⟩ := represent a (show mass t = m-1+1 by omega)
  have y := List.all_eq_true.mp w p x
  simp only [passes,Bool.or_eq_true,decide_eq_true_eq,e.defect] at y
  obtain ⟨u,z,s,l,o⟩ := witness_minor (y.resolve_left k.not_gt)
  obtain ⟨q,j,d⟩ := e.lift z
  have := e.sizes.1
  have := d.sizes.1
  exact o ((c d).trans (forced v j (by omega) (l.trans_eq d.defect)))

theorem apply_tests (c : Stable a f) (x : 5 ≤ i) (y : r < i+1)
    (h : test a f r (i+1) 1 true) (l : test a f r (i+2) 2 false)
    (p : i ≤ k) (q : i ≤ m) (g : Off (Fin n) r k m) :
    Off (Word n) (r+1) (k+1) (m+2) := by
  obtain ⟨d,u,v⟩ := g
  exact ⟨_,(certify c y h).step (free _) (by omega) (by omega) u,
    (certify c (by omega) l).step (free _) (by omega) (by omega) v⟩

#print axioms certify
#print axioms apply_tests
end Bounds562.Step.Orbit
