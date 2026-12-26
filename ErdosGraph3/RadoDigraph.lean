import ErdosGraph3.RadoUniform
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Problem 112 with Mathlib digraphs

Here the independent set has exactly n elements. A transitive
tournament is a list of distinct vertices with forward arcs. This
is the formulation of the numbered problem in Formal Conjectures.
-/

noncomputable section
namespace Bounds112

def property (n m N : ℕ) : Prop :=
  ∀ G : Digraph (Fin N),
    (∃ s : Finset (Fin N), s.card = n ∧
      G.toSimpleGraphInclusive.IsIndepSet (s : Set (Fin N))) ∨
    ∃ l : List (Fin N), l.length = m ∧ l.Nodup ∧ l.Pairwise G.Adj

def directed (n m : ℕ) : ℕ := sInf {N | property n m N}

theorem triple_iff {V : Type} (G : Digraph V) :
    Triangle G.Adj ↔ ∃ l : List V, l.length = 3 ∧ l.Nodup ∧ l.Pairwise G.Adj := by
  constructor
  · rintro ⟨x,y,z,xy,yz,xz,a,b,c⟩
    exact ⟨[x,y,z],by simp [xy,xz,yz,a,b,c]⟩
  · rintro ⟨l,n,nd,f⟩
    rcases l with _|⟨x,_|⟨y,_|⟨z,_|⟨t,l⟩⟩⟩⟩ <;> simp at n
    simp at nd f
    exact ⟨x,y,z,nd.1.1,nd.2,nd.1.2,f.1.1,f.2,f.1.2⟩

theorem independent_iff {V : Type} (G : Digraph V) (s : Finset V) :
    Independent G.Adj s ↔ G.toSimpleGraphInclusive.IsIndepSet (s : Set V) := by
  constructor
  · intro h x hx y hy ne e
    rcases e.2 with t|t
    · exact h x hx y hy ne t
    · exact h y hy x hx ne.symm t
  · intro h x hx y hy ne a
    exact h hx hy ne ⟨ne,Or.inl a⟩

theorem property_three {n N : ℕ} : property n 3 N ↔ Forces n N := by
  constructor
  · intro h G
    let D : Digraph (Fin N) := ⟨G⟩
    rcases h D with ⟨s,size,ind⟩ | b
    · exact Or.inl ⟨s,size.ge,(independent_iff D s).mpr ind⟩
    · exact Or.inr ((triple_iff D).mpr b)
  · intro h G
    rcases h G.Adj with ⟨s,size,ind⟩ | b
    · obtain ⟨t,sub,sz⟩ := Finset.exists_subset_card_eq size
      exact Or.inl ⟨t,sz,(independent_iff G t).mp
        (fun _ hx _ hy => ind _ (sub hx) _ (sub hy))⟩
    · exact Or.inr ((triple_iff G).mp b)

theorem directed_three (n : ℕ) : directed n 3 = dirRamsey3 n := by
  have h : property n 3 (dirRamsey3 n) := property_three.mpr (threshold n)
  exact le_antisymm (csInf_le' h) (le_csInf ⟨_,h⟩
    (fun _ e => least_threshold (property_three.mp e)))

theorem erdos112_upper {n : ℕ} (hn : 1 ≤ n) :
    20 * directed n 3 + 10 ≤ 17*n^2 + 13*n := by
  rw [directed_three]
  exact upper_polynomial hn

theorem erdos112_table {j : ℕ} (h : j ≤ 255) :
    directed (j+1) 3 ≤ table j + 1 := by
  rw [directed_three]
  exact table_upper h

#print axioms directed_three
#print axioms erdos112_upper
end Bounds112
