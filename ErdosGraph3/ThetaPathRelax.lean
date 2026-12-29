import ErdosGraph3.ThetaPathMoment

/-!
# Low-degree deletion and a family of linear bounds

Apply the moment bound at minimum degree at least 5t/2.
Below that degree the loss on deleting one vertex is covered
by the term linear in the number of vertices.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {t n k : ℕ} {H : SimpleGraph (Fin k)} {r : ℝ}

def Test (t : ℕ) (r : ℝ) (n e : ℕ) : Prop :=
  6*r^2 * e ≤ ((t-1 : ℕ) : ℝ)*t*(n : ℝ)^2 + n*(2*r^3+3*(5*t)*r^2)

lemma full_test {G : SimpleGraph (Fin n)} (ht : 0 < t) (no : ¬theta t ⊑ G)
    (w : 5*(t:ℝ) ≤ 2*r) (d : ∀ x, 5*t ≤ 2*D G x) : Test t r n G.edgeSet.ncard := by
  have p : 0 < 5*(t:ℝ) := by positivity
  have z := moment G p (by linarith : 0 ≤ r) w (by exact_mod_cast d)
  have a : (weight G : ℝ) ≤ ((t-1 : ℕ) : ℝ)*t*(Fintype.card (Fin n) : ℝ)^2 +
      5*t*(∑ x, (D G x : ℝ)^2) := by exact_mod_cast weight_upper no
  rw [Fintype.card_fin] at z a
  unfold Test
  linarith only [z,a]

lemma Test.lift {e f : ℕ} (h : Test t r n f) (w : 5*(t:ℝ) ≤ 2*r)
    (s : 2*e ≤ 2*f + 5*t) : Test t r (n+1) e := by
  have p : 0 ≤ r := by linarith [show 0 ≤ (t:ℝ) by positivity]
  have a : 2*(e:ℝ) ≤ 2*f+5*t := by exact_mod_cast s
  have b : ((t-1 : ℕ) : ℝ)*t*(n : ℝ)^2 ≤ ((t-1 : ℕ) : ℝ)*t*((n:ℝ)+1)^2 := by
    gcongr
    linarith
  unfold Test at h ⊢
  rw [Nat.cast_succ]
  linarith only [h,b,mul_le_mul_of_nonneg_left a (sq_nonneg r),pow_nonneg p 3]

theorem linear_bound (ht : 0 < t) (e : 0 < H.edgeSet.ncard) (sub : H ⊑ theta t)
    (w : 5*(t:ℝ) ≤ 2*r) (n : ℕ) : Test t r n (extremalNumber n H) := by
  induction n with
  | zero =>
    obtain ⟨G,f,eq⟩ := maximal_free 0 e
    rw [← eq]
    exact full_test ht (fun c => f (sub.trans c)) w (fun x => Fin.elim0 x)
  | succ n ih =>
    obtain ⟨G,f,eq⟩ := maximal_free (n+1) e
    rw [← eq]
    by_cases d : ∀ x, 5*t ≤ 2*D G x
    · exact full_test ht (fun c => f (sub.trans c)) w d
    push Not at d
    obtain ⟨x,low⟩ := d
    apply ih.lift w
    have m := card_edgeFinset_deleteIncidenceSet_le_extremalNumber f x
    rw [card_edgeFinset_deleteIncidenceSet,Fintype.card_fin,Nat.add_sub_cancel,← edges,
        ← degree_eq] at m
    omega

#print axioms full_test
#print axioms Test.lift
#print axioms linear_bound
end Bounds766.Theta
