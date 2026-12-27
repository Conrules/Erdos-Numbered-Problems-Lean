import ErdosGraph3.FiveBatch
import ErdosGraph3.FiveWeights

/-!
# Five-vertex hosts for rainbow copies in problem 811

We read nine edges, in order 01 02 12 03 13 23 04 14 24.
The missing edge is 34. The following alternatives differ only
by permutations of the vertices inside each host.

* split: K5 minus the disjoint union of a two-edge path and an edge
* book: three triangles sharing an edge
* fork: K5 minus two adjacent edges
* wheel: K5 minus two disjoint edges
* almost: K5 minus one edge

A hit requires all colours on one of the displayed edge sets to differ.
-/

namespace Bounds811.Five

inductive Host where
  | split | book | fork | wheel | almost

namespace Host

variable {α β : Type*}

def options (k : Host) (a b c d e f g h i : α) : List (List α) :=
  match k with
  | .split => [[a,d,e,f,g,h,i],[b,d,e,f,g,h,i],[c,d,e,f,g,h,i]]
  | .book => [[a,b,c,e,f,h,i],[a,b,c,d,f,g,i],[a,b,c,d,e,g,h]]
  | .fork => [[a,b,c,e,f,g,h,i],[a,b,c,d,f,g,h,i],[a,b,c,d,e,g,h,i],
      [a,b,c,d,e,f,h,i],[a,b,c,d,e,f,g,i],[a,b,c,d,e,f,g,h]]
  | .wheel => [[b,c,d,e,f,g,h,i],[a,c,d,e,f,g,h,i],[a,b,d,e,f,g,h,i]]
  | .almost => [[a,b,c,d,e,f,g,h,i]]

theorem options_map (k : Host) (u : α → β) (a b c d e f g h i : α) :
    k.options (u a) (u b) (u c) (u d) (u e) (u f) (u g) (u h) (u i) =
    (k.options a b c d e f g h i).map (List.map u) := by
  cases k <;> rfl

def mark [DecidableEq α] (k : Host) (a b c d e f g h i : α) : ℤ :=
  if (k.options a b c d e f g h i).any (fun l => decide l.Nodup) then 1 else 0

theorem mark_map [DecidableEq α] [DecidableEq β] (k : Host) (u : α → β)
    (hu : Function.Injective u) (a b c d e f g h i : α) :
    k.mark (u a) (u b) (u c) (u d) (u e) (u f) (u g) (u h) (u i) =
    k.mark a b c d e f g h i := by
  have eq (l : List α) : (l.map u).Nodup ↔ l.Nodup :=
    ⟨List.Nodup.of_map _, fun h => h.map hu⟩
  simp [mark, options_map, List.any_eq_true, eq]

def signal {m : ℕ} (k : Host) : Func m := read9 k.mark

end Host

namespace Atlas
variable {m : ℕ} (D : Atlas m)

def cost (k : Host) (a b c d e f g h i : C m) : ℤ :=
  2 * D.pair a b c d e f g h i +
  D.price a b c d e f g + D.price a b c g h i d -
  2 * scale * k.mark a b c d e f g h i

theorem cost_perm (k : Host) (σ : Equiv.Perm (C m)) (a b c d e f g h i : C m) :
    D.cost k (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) =
    D.cost k a b c d e f g h i := by
  unfold cost
  rw [D.pair_perm,D.price_perm,D.price_perm,k.mark_map σ σ.injective]

/-- The three inequalities needed for a palette of size m. -/
def Works (k : Host) (den : ℤ) : Prop :=
  (∀ a b c d e f, 0 ≤ ∑ t, D.price a b c d e f t) ∧
  (∀ a b c d e f g h i, D.entry a b c d e f g h i = D.cost k a b c d e f g h i) ∧
  (∀ a b c d e f g h i j, den * D.ten a b c d e f g h i j ≤ -(20 * scale))

#print axioms cost_perm
end Atlas
end Bounds811.Five
