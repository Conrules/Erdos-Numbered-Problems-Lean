import ErdosGraph3.EvenCliqueHost

/-!
# The polygon on the original point side

Between consecutive point visits there is a nonempty sequence
of line copies. It stays in one fibre, so its underlying line
joins those two points.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

variable [NeZero n] {v : Fin n → Vertex P L t}

def points (v : Fin n → Vertex P L t) := univ.filter fun i => occupied (v i)

omit [NeZero n] in
@[simp] lemma mem_points {i : Fin n} : i ∈ points v ↔ occupied (v i) := by
  simp [points]

lemma balance (g : Wheel (host R t) v) : #(points v) ≤ #(points v)ᶜ := by
  apply card_le_card_of_injOn (fun i => i+1)
  · intro i b
    exact mem_compl.mpr (fun h => shifts (g i) (mem_points.mp b) (mem_points.mp h))
  exact fun _ _ _ _ h => add_right_cancel h

lemma read_point (g : Wheel (host R t) v) (i : Fin n) (b : i ∈ points v) :
    ∃ x : P, ∃ l : L × Fin t, v i = .inl x ∧ v (i+1) = .inr l ∧ R x l.1 := by
  have c := g i
  cases e : v i with
  | inl x =>
    rw [e] at c
    obtain ⟨l,y,r⟩ := forward_line c
    exact ⟨x,l,rfl,y,r⟩
  | inr _ =>
    have h := mem_points.mp b
    rw [e] at h
    exact False.elim h

lemma extract [NeZero m] (g : Wheel (host R t) v) (u : Injective v) (h : #(points v) = m) :
    ∃ p : Fin m → P, ∃ l : Fin m → L × Fin t, Injective p ∧
      Polygon R p (fun i => (l i).1) ∧
      ∀ i, v (Finset.orderEmbOfFin _ h i + 1) = .inr (l i) := by
  let f := Finset.orderEmbOfFin _ h
  choose p l a b c using fun i => read_point g (f i) (orderEmbOfFin_mem _ h i)
  refine ⟨p,l,fun i j e => f.injective (u ((a i).trans ((congrArg Sum.inl e).trans
    (a j).symm))),?_,b⟩
  intro i
  refine ⟨c i,?_⟩
  have w : lives R (l i).1 (v (f i + 1)) := by rw [b]; exact rfl
  have z : lives R (l i).1 (v (f (i+1))) :=
    gap (C := fun j => lives R (l i).1 (v j)) h i w
      (fun j d => keeps (g j) (mt mem_points.mpr d))
  rw [a] at z
  exact z

#print axioms balance
#print axioms read_point
#print axioms extract
end Bounds572.Clique
