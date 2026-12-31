import ErdosGraph3.BicliqueRowsLocal

/-!
# Links of a set of rows

In the absence of an (a+2) by n rectangle of ones,
apply the pair bound after fixing any a rows.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

def rectangle (A : V → W → Prop) (X : Finset V) (Y : Finset W) (m n : ℕ) :=
  ∃ S ⊆ X, #S = m ∧ ∃ T ⊆ Y, #T = n ∧ ∀ x ∈ S, ∀ i ∈ T, A x i

def ones (A : V → W → Prop) (X : Finset V) (i : W) := X.filter fun x => A x i

def active (A : V → W → Prop) (Y : Finset W) (H : Finset V) :=
  Y.filter fun i => ∀ x ∈ H, A x i

lemma avoid (h : ¬rectangle A X Y (a+2) n) (l : H ∈ X.powersetCard a) :
    cap A (X \ H) (active A Y H) n := by
  intro x j y k d
  rw [common_eq,Nat.cast_le]
  by_contra! q
  obtain ⟨T,b,c⟩ := exists_subset_card_eq q.le
  obtain ⟨p,v⟩ := mem_powersetCard.mp l
  obtain ⟨e,f⟩ := mem_sdiff.mp j
  obtain ⟨g,u⟩ := mem_sdiff.mp k
  apply h
  refine ⟨insert x (insert y H),insert_subset e (insert_subset g p),?_,T,?_,c,?_⟩
  · rw [card_insert_of_notMem (by simp [d,f]),card_insert_of_notMem u,v]
  · exact fun i m => (mem_filter.mp (mem_filter.mp (b m)).1).1
  intro z w i m
  obtain ⟨r,s,t⟩ := mem_filter.mp (b m)
  rcases mem_insert.mp w with j|j
  · exact j.symm ▸ s
  rcases mem_insert.mp j with j|j
  · exact j.symm ▸ t
  exact (mem_filter.mp r).2 _ j

theorem on_subset (hr : 8 ≤ r) (nr : (n:ℝ) ≤ r^4)
    (h : ¬rectangle A X Y (a+2) n) (l : H ∈ X.powersetCard a) :
    edges A (X \ H) (active A Y H) - (((#X:ℝ)-a)/4+1)*#(active A Y H) ≤
      ((#X:ℝ)-a)*level r + 3*r^9 := by
  obtain ⟨p,v⟩ := mem_powersetCard.mp l
  have e : (#(X \ H):ℝ) = (#X:ℝ) - a := by
    rw [card_sdiff_of_subset p,Nat.cast_sub (card_le_card p),v]
  rw [← e]
  exact local_bound hr fun x i y j d => (avoid h l x i y j d).trans nr
#print axioms avoid
#print axioms on_subset
end Bounds560.Matrix
