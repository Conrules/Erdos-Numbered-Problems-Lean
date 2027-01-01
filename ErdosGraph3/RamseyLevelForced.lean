import ErdosGraph3.RamseyLevelPair

/-!
# Both colours on a single order pattern in every large subcube

At any dimension exceeding the adjacent Ramsey threshold,
reading an arbitrary function of the levels on increasing
caterpillars forces both colours on the right-pair pattern.
Its lowest split may be specified in advance, along with all
bits outside the chosen subcube.
-/

noncomputable section
namespace Bounds562.Step.Pattern
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r d : ℕ} {i j : Fin n} {x y w : Word n}
  {A B S T U V : Finset (Word n)} {D E J : Finset (Fin n)}
  {p q t u v : Shape} {b : Bool}
  {g : Finset (Word n) → Bool} {c : Finset (Fin n) → Bool}

theorem Host.force (h : Host i j D A B) (p : 3 ≤ r) (l : #D+1 = k)
    (e : Reads g c r) (x : MonoOn r c D b) (v : Avoid g (r+1) (k+1) b) :
    ∃ S ⊆ A ∪ B, #S = r+1 ∧ RightPair j r S ∧ g S = !b := by
  have f := v _ (h.size l)
  unfold MonoOn at f
  push Not at f
  obtain ⟨S,u,m,z⟩ := f
  rcases h.edges p u m with ⟨a,o⟩|a
  · exact False.elim (z (e.present a m o x))
  exact ⟨S,u,m,a,by cases b <;> cases q : g S <;> simp_all only [Bool.not_false,
    Bool.not_true,ne_eq,not_true_eq_false]⟩

lemma local_pair (p : 3 ≤ r) (q : r < k) (e : Reads g c r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) (h : AboveIndex j D)
    (m : Ramsey r (k-1) k ≤ #D) (w : Word n) (b : Bool) :
    ∃ S, #S = r+1 ∧ RightPair j r S ∧ g S = b ∧ Frozen S w (insert j D) := by
  obtain ⟨E,l,v,x⟩ := Two.nearby q (fun b => e.inherit (a b)) D m (!b)
  obtain ⟨i,A,B,t,y⟩ := host (D := E) (j := j) (fun i u => h _ (l u))
    (card_pos.mp (by omega)) w
  obtain ⟨S,u,d,z,f⟩ := t.force p v e x (a _)
  rw [Bool.not_not] at f
  exact ⟨S,d,z,f,fun s j i g => y s (u j) i (fun r => g ((insert_subset_insert _ l) r))⟩

theorem half_pair (p : 3 ≤ r) (q : r < k) (e : Reads g c r)
    (a : ∀ b, Avoid g (r+1) (k+1) b) (h : AboveIndex j D)
    (m : R r k - 1 < 2 * #D) (w : Word n) (b : Bool) :
    ∃ S, #S = r+1 ∧ RightPair j r S ∧ g S = b ∧ Frozen S w (insert j D) :=
  local_pair p q e a h (by have := Two.double p q; omega) w b

#print axioms Host.force
#print axioms local_pair
#print axioms half_pair
end Bounds562.Step.Pattern
