import ErdosGraph3.CubeShapePad

/-!
# An infimum over finite models with replacement

The profile at p is the infimum of the square probability
for two independent random directions in any positive finite
dimension, subject to edge density at least p. The next files
identify it with the limiting ordinary square density.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

def models (p : ℝ) : Set ℝ := {q | ∃ (n : ℕ) (g : Rules (Fin n)),
  0 < n ∧ Blind univ g ∧ p*n ≤ mass g ∧ area g ≤ q*n^2}

def profile (p : ℝ) := sInf (models p)

theorem member_nn (h : q ∈ models p) : 0 ≤ q := by
  obtain ⟨n,g,hn,_,_,z⟩ := h
  exact nonneg_of_mul_nonneg_left ((area_nn g).trans z) (by positivity : (0:ℝ) < n^2)

theorem profile_le (h : q ∈ models p) : profile p ≤ q :=
  csInf_le (show BddBelow (models p) from ⟨0,fun _ e => member_nn e⟩) h

theorem one_mem (hp : p ≤ 1) : 1 ∈ models p := by
  refine ⟨1,allOn 1,by decide,on_blind _,?_,?_⟩
  · simpa [mass,on_edge] using hp
  rw [one_mul]
  exact area_le _

theorem inhabited (hp : p ≤ 1) : (models p).Nonempty := ⟨1,one_mem hp⟩

theorem profile_nn (hp : p ≤ 1) : 0 ≤ profile p :=
  le_csInf (inhabited hp) fun _ z => member_nn z

theorem profile_unit (hp : p ≤ 1) : profile p ≤ 1 := profile_le (one_mem hp)

theorem profile_mono (e : p ≤ q) (u : q ≤ 1) : profile p ≤ profile q := by
  refine le_csInf (inhabited u) fun s hs => profile_le ?_
  obtain ⟨n,g,hn,b,w,t⟩ := hs
  exact ⟨n,g,hn,b,(mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)).trans w,t⟩

theorem test (hn : 0 < n) (b : Blind univ g) (u : p*n ≤ mass g) :
    profile p * n^2 ≤ area g := by
  have hn' : (0:ℝ) < n^2 := by positivity
  apply (le_div_iff₀ hn').mp
  exact profile_le ⟨n,g,hn,b,u,(div_le_iff₀ hn').mp le_rfl⟩

theorem approximate (hp : p ≤ 1) (e : profile p < q) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → ∃ g : Rules (Fin n),
      Blind univ g ∧ p*n ≤ mass g ∧ area g ≤ q*n^2 + 2*m*n := by
  obtain ⟨s,u,r⟩ := exists_lt_of_csInf_lt (inhabited hp) e
  have b := (member_nn u).trans r.le
  obtain ⟨m,f,hm,v,w,t⟩ := u
  refine ⟨m,hm,fun _ l => pad hm l v hp b w ?_⟩
  exact t.trans (mul_le_mul_of_nonneg_right r.le (sq_nonneg _))

end Shape

#print axioms Shape.profile_mono
#print axioms Shape.test
#print axioms Shape.approximate
end Bounds86
