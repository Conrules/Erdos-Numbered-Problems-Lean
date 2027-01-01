import ErdosGraph3.RamseyOptimalLift

/-!
# The two additive certificates from the bounded tests

The first broad split is either covered by its own record or
is close to the root with a small side of size at most four.
In the latter case apply a nested test to the other side.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

theorem Verified.reach (rows : Verified) (a : Eligible m) (x : 1 ≤ h) (y : h ≤ 2)
    (w : mass t = m+h) (g : h ≤ gap t) :
    Reach (masks m) (opposite h) t h := by
  obtain ⟨d,p,q,v⟩ := view (by omega : 0 < gap t)
  have f : (record d p q).total-h = m := by rw [←v.size]; omega
  by_cases b : h+2 < d+mass p ∨ grade q = 0
  · have k : h ≤ (record d p q).grade := by
      rw [←v.grade_eq,grade]
      omega
    have l := rows.direct v.valid x y (by rwa [f]) k b
    rw [f] at l
    exact v.direct_test l
  push Not at b
  have u : 0 < gap q := by unfold grade at b; omega
  obtain ⟨l,X,Y,j⟩ := view u
  have i : d+mass p+(record l X Y).total-h = m := by
    rw [←j.size]
    exact f
  have k := rows.inside j.valid x y (i := d) (j := mass p) (by rwa [i]) v.low b.1
  rw [i] at k
  exact v.inside_test j b.1 k

theorem Verified.certify (rows : Verified) (a : Eligible (r+1))
    (x : 1 ≤ h) (y : h ≤ 2) (b : opposite h ≠ z) :
    Cert (by_shape (colour (masks (r+1)))) r (r+1+h) h z := by
  intro t w g f
  obtain ⟨u,l,i,j,v⟩ := rows.reach a x y w g
  exact b (v.symm.trans (forced f l (by omega) j))

#print axioms Verified.reach
#print axioms Verified.certify
end Bounds562.Step.Optimal
