import ErdosGraph3.BipartiteRectangle
import ErdosGraph3.BipartiteWidth

/-!
# Combining the two rank inequalities with the integral moment

The high set T has at least (k-1)l rows. Its rectangular
moment improves the upper bound on the admissible rank
whenever t(r-1) is strictly between l and 2l.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}
variable {s : ℕ} {d t l : ℚ} {D B W : Matrix V V ℚ}
variable {r : ℚ} {M : Matrix V V ℚ}

variable {k x n u : ℕ} {L T : Finset V}

theorem Stage.lower (a : Stage X E P s d t r L) :
    (#L:ℚ)^2 ≤ (s:ℚ)*P.trace^2 := by
  have v : X*P*P = X*P := by rw [mul_assoc,a.proj.proj]
  exact rank_lower a.symW a.proj a.pw v a.tr (by exact_mod_cast a.present) (a.reg.norm a.proj)

theorem Stage.wide (a : Stage X E P s d n (↑(k+u+1:ℕ)) L)
    (pos : 0 < s) (eq : s+n = n*k+1)
    (hk : 3 ≤ k) (en : n = k+1+x) (ux : u ≤ x) (xk : x ≤ k)
    (window : (k^2+x^2)^2 ≤ k^3*n)
    (lo : k*n ≤ #L) (hi : #L ≤ k*n+1) (big : (k-1)*#L ≤ #T)
    (ints : integral X) (out : ∀ i ∈ T, i ∉ L)
    (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = n) : False := by
  obtain ⟨g,hg⟩ := natural_rank a.proj
  have f := a.reg.rank_upper a.rim a.proj a.tr a.gap pos (by exact_mod_cast a.present)
  rw [hg] at f
  have gk : g ≤ k+u := Nat.le_of_lt_succ (by exact_mod_cast f)
  have l := a.lower
  rw [hg] at l
  apply Width.squeeze (s := s) hk en window (by rw [mul_comm k]; omega) lo ux (g := g)
    (by exact_mod_cast l)
  by_cases z : u = 0
  · subst u
    simp only [add_zero] at gk
    nlinarith
  have b := a.variance ints out rows
  rw [hg,Nat.cast_add (k+u),Nat.cast_one,Nat.cast_add k u,add_sub_cancel_right] at b
  have hs : (s:ℚ) = (n:ℚ)*(k-1)+1 := by
    have e : (s:ℚ)+n = (n:ℚ)*k+1 := by exact_mod_cast eq
    linarith
  have h : ((k:ℚ)-1)*(#L:ℚ) ≤ (#T:ℚ) := by
    rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast big
  have v := Width.short (k := (k:ℚ)) (t := (n:ℚ)) (u := (u:ℚ))
    (by exact_mod_cast hk) (by exact_mod_cast (show 4 ≤ n by omega))
    (by exact_mod_cast (show k < n by omega)) (by exact_mod_cast (show 1 ≤ u by omega))
    (by exact_mod_cast ux.trans xk) hs (by exact_mod_cast lo) (by exact_mod_cast hi) h
    (sub_nonneg.mpr (by exact_mod_cast gk)) b
  exact_mod_cast v

theorem regular_wide [Nonempty V] (h : Regular X E s d n)
    (rim : Rim X E (cut L X) (cut L (J V)) (#L:ℚ) (↑(k+u+1:ℕ)))
    (loss : X.trace + (#L:ℚ) = d) (gap : #L = s+(k+u+1))
    (supp : ∀ i ∉ L, ∀ j, E i j = 0)
    (pos : 0 < s) (irr : ¬ IsSquare s) (eq : s+n = n*k+1)
    (hk : 3 ≤ k) (en : n = k+1+x) (ux : u ≤ x) (xk : x ≤ k)
    (window : (k^2+x^2)^2 ≤ k^3*n)
    (lo : k*n ≤ #L) (hi : #L ≤ k*n+1) (big : (k-1)*#L ≤ #T)
    (ints : integral X) (out : ∀ i ∈ T, i ∉ L)
    (rows : ∀ i ∈ T, ∑ j ∈ L, X i j = n) : False := by
  obtain ⟨P,p⟩ := project h.symmetric
  have u' : (X*P).trace = -(#L:ℚ) := by rw [h.sum_trace p pos irr]; linarith
  have a : Stage X E P s d n (↑(k+u+1:ℕ)) L :=
    ⟨h,rim,supported supp,p,u',by exact_mod_cast gap,by omega⟩
  exact a.wide pos eq hk en ux xk window lo hi big ints out rows

#print axioms regular_wide
end Bounds558.Trace
