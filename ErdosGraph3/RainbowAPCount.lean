import ErdosGraph3.RainbowAPLatin

/-!
# Counting the admissible rows for each difference

Group the occupied cells by d. This is a bijection
on each diagonal with the rows that give a valid column.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

def starts (m b h d : ℕ) :=
  (range m).filter fun x => h ≤ x+d ∧ x+d < h+b

@[simp] lemma mem_starts :
    k ∈ starts m b h d ↔ k < m ∧ h ≤ k+d ∧ k+d < h+b := by
  simp [starts]

def diff (m h : ℕ) (p : Fin n × Fin n) := p.2.val+h-(m+p.1.val)

lemma mem_diagonal :
    (x,y) ∈ (cells (band m h S) univ univ).filter (fun p => diff m h p = d) ↔
    x.val < m ∧ m ≤ y.val ∧ d ∈ S ∧ y.val+h = m+x.val+d := by
  rw [mem_filter,mem_cells]
  simp only [mem_univ,true_and,band,diff]
  constructor
  · rintro ⟨⟨a,b,k,t,u⟩,e⟩
    have g : k = d := by omega
    subst k
    exact ⟨a,b,t,u⟩
  rintro ⟨a,b,t,u⟩
  exact ⟨⟨a,b,d,t,u⟩,by omega⟩

lemma length (p : n = m+b) (h : ℕ) (t : d ∈ S) :
    #((cells (band (n := n) m h S) univ univ).filter (fun q => diff m h q = d)) =
      #(starts m b h d) := by
  apply card_bij (fun q _ => q.1.val)
  · rintro ⟨x,y⟩ hy
    obtain ⟨a,z,_,e⟩ := mem_diagonal.mp hy
    exact mem_starts.mpr (show x.val < m ∧ h ≤ x.val+d ∧ x.val+d < h+b by omega)
  · rintro ⟨x,y⟩ hy ⟨z,w⟩ hw e
    have u := (mem_diagonal.mp hy).2.2.2
    have v := (mem_diagonal.mp hw).2.2.2
    change x.val = z.val at e
    exact Prod.ext (Fin.ext e) (Fin.ext (show y.val = w.val by omega))
  intro x hx
  obtain ⟨a,z,r⟩ := mem_starts.mp hx
  refine ⟨(⟨x,by omega⟩,⟨m+x+d-h,by omega⟩),mem_diagonal.mpr ?_,rfl⟩
  dsimp
  exact ⟨a,by omega,t,by omega⟩

theorem count (p : n = m+b) (h : ℕ) (S : Finset ℕ) :
    #(cells (band (n := n) m h S) univ univ) = ∑ d ∈ S, #(starts m b h d) := by
  have a : ∀ q ∈ cells (band (n := n) m h S) univ univ, diff m h q ∈ S := by
    rintro ⟨x,y⟩ u
    obtain ⟨d,t,e⟩ := (mem_cells.mp u).2.2.2.2
    have k : diff m h (x,y) = d := by simp [diff,e]
    exact k.symm ▸ t
  rw [card_eq_sum_card_fiberwise a]
  exact sum_congr rfl fun _ t => length p h t

#print axioms mem_diagonal
#print axioms length
#print axioms count
end Bounds810.AP
