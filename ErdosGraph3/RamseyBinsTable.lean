import ErdosGraph3.RamseyBinsCounts

/-!
# Checking one-step avoidance through bounded compositions

Enumerating occupancy vectors suffices. Every list in the test
stands for all choices of the indicated number of points from
each bin. For each vector of total r+1 we check for a deletion
of each colour.
-/

noncomputable section
namespace Bounds562.Step.Bins
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I] {f : V → I}
  {S : Finset V} {i : I} {x : V} {l : List I} {u t : List ℕ} {m r n b : ℕ}

variable {P : List ℕ → Bool} {a : Bool}

def vectors (b : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, m => if m = 0 then [[]] else []
  | n+1, m => (List.range (min m b + 1)).flatMap fun i =>
      (vectors b n (m-i)).map (i::·)

lemma listed (h : u.length = n) (g : u.sum = m) (p : ∀ i ∈ u, i ≤ b) :
    u ∈ vectors b n m := by
  subst n m
  induction u with
  | nil => simp [vectors]
  | cons a t ih =>
    rw [List.length_cons,List.sum_cons,vectors]
    have l := p a List.mem_cons_self
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨t,?_,rfl⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact ih fun i w => p i (List.mem_cons_of_mem _ w)

omit [DecidableEq V] in
lemma counted {f : V → Fin n} (p : ∀ i, load f S i ≤ b) :
    counts f S (List.finRange n) ∈ vectors b n #S := by
  apply listed
  · simp [counts]
  · unfold counts
    rw [←Fin.sum_univ_def]
    simpa [load] using sum_card_fiberwise_eq_card_filter S univ f
  intro i w
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp w
  exact p j

def test (P : List ℕ → Bool) (u : List ℕ) :=
  (drops u).any P && (drops u).any (fun v => !P v)

def Valid (P : List ℕ → Bool) (n b r : ℕ) :=
  (vectors b n (r+1)).all (test P)

def paint (P : List ℕ → Bool) (f : V → Fin n) (S : Finset V) :=
  P (counts f S (List.finRange n))

theorem sound {f : V → Fin n} (h : Valid P n b r = true)
    (p : ∀ S i, load f S i ≤ b) (a : Bool) : Avoid (paint P f) r (r+1) a := by
  intro S i g
  have k := counted (p S)
  rw [i] at k
  have l := List.all_eq_true.mp h _ k
  simp only [test,Bool.and_eq_true] at l
  have w : ∃ v ∈ drops (counts f S (List.finRange n)), P v ≠ a := by
    cases a
    · obtain ⟨v,m,t⟩ := List.any_eq_true.mp l.1
      exact ⟨v,m,by simp [t]⟩
    obtain ⟨v,m,t⟩ := List.any_eq_true.mp l.2
    exact ⟨v,m,by simpa using t⟩
  obtain ⟨v,m,t⟩ := w
  obtain ⟨x,y,_,o⟩ := realize (List.nodup_finRange n) m
  have d := g (S.erase x) (erase_subset _ _) (by rw [card_erase_of_mem y,i]; omega)
  exact t (by rwa [paint,o] at d)

#print axioms counted
#print axioms sound
end Bounds562.Step.Bins
