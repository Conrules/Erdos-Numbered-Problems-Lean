import ErdosGraph3.ThreeEdgesRoots

/-!
# Classifying a two-vertex remainder with three available edges

The two internal vertices use all three remaining edges.
Since every other vertex must have positive degree, this
accounts for all vertices of the graph. The two endpoints
are either distinct or a single common root.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


variable [Fintype V]

structure Pair (G : SimpleGraph V) (A : Finset V) (x y r₁ r₂ : V) : Prop where
  outside : Aᶜ = {x,y}
  first : r₁ ∈ A
  second : r₂ ∈ A
  link : G.Adj x y
  left : G.Adj x r₁
  right : G.Adj y r₂
  only_left : ∀ z ∈ A, G.Adj x z → z = r₁
  only_right : ∀ z ∈ A, G.Adj y z → z = r₂

def Triangle (G : SimpleGraph V) (A : Finset V) := ∃ x y r, Pair G A x y r r

lemma Pair.model {b₀ : Bool} (h : Pair G A x y r₁ r₂) (s : 4 ≤ #A)
    (b : r₁ = r₂ ↔ b₀ = true) : Ear.Model G A Aᶜ b₀ := by
  refine ⟨disjoint_compl_right,by rw [h.outside,card_pair h.link.ne];omega,
    x,y,r₁,r₂,?_,?_,h.link.ne,h.first,h.second,b,h.only_left,h.only_right,?_⟩
  · simp [h.outside]
  · simp [h.outside]
  have a : (Aᶜ.erase x).erase y = ∅ := by ext; simp [h.outside];tauto
  rw [a]
  intro T i v
  obtain ⟨z,t⟩ := v
  exact (notMem_empty _ (i t)).elim

variable [DecidableRel G.Adj]

lemma remain (p : ∀ x, 0 < G.degree x)
    (h : G.edgeSet.ncard ≤ edges G A + t) (l : t ≤ 3) (i : D ⊆ Aᶜ)
    (a : ∀ x ∈ D, Bounds567.deg G A x ≤ 1)
    (b : ∀ x ∈ D, 2 ≤ Bounds567.deg G (A ∪ D) x) (e : #D = 2) :
    t = 3 ∧ ∃ x y r₁ r₂, Pair G A x y r₁ r₂ := by
  obtain ⟨x,y,d,rfl⟩ := card_eq_two.mp e
  have f : x ∈ ({x,y} : Finset V) := by simp
  have g : y ∈ ({x,y} : Finset V) := by simp
  have j := mem_compl.mp (i f)
  have k := mem_compl.mp (i g)
  have w := Bridge.two_high (mem_union_right A f) (mem_union_right A g) d j k
    subset_union_left (b x f) (b y g)
  have z := parts G (A ∪ {x,y})
  have c := spent (A := A ∪ {x,y}) p (by omega)
  have u : Aᶜ = {x,y} := by
    refine Subset.antisymm (fun r o => ?_) i
    have v : r ∈ A ∪ {x,y} := c.symm ▸ mem_univ _
    exact (mem_union.mp v).resolve_left (mem_compl.mp o)
  obtain ⟨m,r,l₁,o₁,q₁⟩ := root j k d (a x f) (b x f)
  obtain ⟨_,s,l₂,o₂,q₂⟩ := root k j d.symm (a y g) (by rw [pair_comm];exact b y g)
  exact ⟨by omega,x,y,r,s,u,l₁,l₂,m,o₁,o₂,q₁,q₂⟩

#print axioms Pair.model
#print axioms remain
end Bounds545.Three
