import ErdosGraph3.CubeCriticalRemoval

/-!
# Comparison with the finite square-free extremal numbers

Write D(n) for the largest edge density of a square-free
subgraph of the n-cube. Deletion and sampling imply
4(p−D(n)) ≤ (n−1)F(p). Conversely F(D(n)) ≤ D(n)/n,
where F denotes the limiting square profile.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Critical

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

open Bounds86.Rate SimpleGraph
variable {i j : Fin n} {x : Finset (Fin n)} {H : Graph n}

theorem max_rule (n : ℕ) :
    ∃ f : Rules (Fin n), Blind univ f ∧ SquareFree univ f ∧
      ∀ g : Rules (Fin n), Blind univ g → SquareFree univ g → density g ≤ density f := by
  let S := univ.filter fun f : Rules (Fin n) => Blind univ f ∧ SquareFree univ f
  have e : S.Nonempty :=
    ⟨clear (allOn n),mem_filter.mpr ⟨mem_univ _,clear_blind (on_blind _),clear_free _⟩⟩
  obtain ⟨f,h,u⟩ := exists_max_image S density e
  obtain ⟨b,t⟩ := (mem_filter.mp h).2
  exact ⟨f,b,t,fun g c r => u g (mem_filter.mpr ⟨mem_univ _,c,r⟩)⟩

def best (n : ℕ) := (max_rule n).choose
def extreme (n : ℕ) := density (best n)

theorem blind (n : ℕ) : Blind univ (best n) := (max_rule n).choose_spec.1
theorem free (n : ℕ) : SquareFree univ (best n) := (max_rule n).choose_spec.2.1

theorem maximal (b : Blind univ f) (u : SquareFree univ f) : density f ≤ extreme n :=
  (max_rule n).choose_spec.2.2 f b u

theorem extreme_le (n : ℕ) : extreme n ≤ 1 := density_le _

theorem extreme_graph (hn : 0 < n) :
    ∃ K : Graph n, K ≤ cube n ∧ ¬cycleGraph 4 ⊑ K ∧
      extreme n*n*2^(n-1) ≤ (K.edgeSet.ncard : ℝ) := by
  refine ⟨realize (blind n),realize_sub _,realize_free _ (free n),?_⟩
  rw [threshold hn (realize_sub _),realize_rule]
  exact (density_eq hn (best n)).le

theorem cap (hn : 0 < n) (h : H ≤ cube n) (z : ¬cycleGraph 4 ⊑ H)
    (v : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) : p ≤ extreme n := by
  exact le_trans ((le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr ((threshold hn h).mp v))
    (maximal (edge_blind H) (edge_square_free z))

theorem free_area (b : Blind univ f) (u : SquareFree univ f) : area f = mass f := by
  have e (i j : Fin n) : sqRate f i j = 0 := by
    have t (x : Finset (Fin n)) : ¬ full f i j x := by
      rintro ⟨l,a,c,d,r,s,v⟩
      exact u i (mem_univ _) j (mem_univ _) l x a c d r s v
    simp [sqRate,ind,t,(uniform _).const]
  rw [area_eq b]
  simp [pairs,e]

theorem upper (hn : 0 < n) : profile (extreme n) * n ≤ extreme n := by
  have u := Shape.test (p := extreme n) hn (blind n) (density_eq hn (best n)).le
  rw [free_area (blind n) (free n),← density_eq hn] at u
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < n)).mp
  unfold extreme at *
  linarith only [u]

theorem lower (hn : 0 < n) (hp : p ≤ 1) :
    4*(p-extreme n) ≤ ((n:ℝ)-1)*profile p := by
  have u : Supports n p (4*n*(p-extreme n)) (4*n) := by
    intro f b
    have w := maximal (clear_blind b) (clear_free f)
    have t := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α := ℝ) n)
    rw [density_eq hn] at t
    linarith only [t,density_eq hn f,removal b]
  have r := transfer hn hp (by positivity) u
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < n)).mp
  linarith only [r]

end Critical

#print axioms Critical.maximal
#print axioms Critical.extreme_graph
#print axioms Critical.cap
#print axioms Critical.upper
#print axioms Critical.lower
end Bounds86
