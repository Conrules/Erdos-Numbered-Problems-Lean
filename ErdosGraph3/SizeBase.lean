import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size Ramsey problem for H₅, Erdős 567(iii)

Notation follows https://www.erdosproblems.com/567 and Formal Conjectures.
The red graph is G and the target in its complement is H. All copies may
have extra edges. Degrees always refer to a specified set of vertices.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

def H5 : SimpleGraph (Fin 5) := cycleGraph 5 ⊔ edge 0 2 ⊔ edge 1 3

variable {V W : Type*}

def near (G : SimpleGraph V) (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

def deg (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := #(near G S x)

def Degenerate (H : SimpleGraph W) (A : Finset W) (d : ℕ) : Prop :=
  ∀ T ⊆ A, T.Nonempty → ∃ x ∈ T, deg H T x ≤ d

/-- A partial copy of H in the blue graph. -/
def Fits (H : SimpleGraph W) (G : SimpleGraph V) (A : Finset W) (B : Finset V) : Prop :=
  ∃ f : W → V, Set.InjOn f A ∧ (∀ x ∈ A, f x ∈ B) ∧
    (∀ x ∈ A, ∀ y ∈ A, H.Adj x y → ¬ G.Adj (f x) (f y))

variable {G : SimpleGraph V} {S B : Finset V} {x y : V}

@[simp] lemma mem_near : y ∈ near G S x ↔ y ∈ S ∧ G.Adj x y := by
  simp [near]

lemma near_subset : near G S x ⊆ S := filter_subset _ _

lemma near_mono (G : SimpleGraph V) (h : S ⊆ B) (x : V) :
    near G S x ⊆ near G B x := filter_subset_filter _ h

lemma deg_mono (G : SimpleGraph V) (h : S ⊆ B) (x : V) :
    deg G S x ≤ deg G B x := card_le_card (near_mono G h x)

lemma deg_lt (G : SimpleGraph V) (hx : x ∈ S) : deg G S x < #S :=
  card_lt_card ⟨near_subset, fun h => ((mem_near.mp (h hx)).2.ne rfl)⟩

lemma deg_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    deg G univ x = G.degree x := by
  rw [deg, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

lemma deg_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, deg G univ x = 2 * #G.edgeFinset := by
  simp_rw [deg_univ, sum_degrees_eq_twice_card_edges]

lemma size_no_isolates [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ x, ∃ y, G.Adj x y) : Fintype.card V ≤ 2 * #G.edgeFinset := by
  rw [← deg_sum]
  simpa using sum_le_sum (s := univ) (f := fun _ : V => 1) (g := deg G univ)
    (fun x _ => show 0 < deg G univ x by rw [deg_univ, degree_pos_iff_exists_adj]; exact h x)

lemma Fits.copy {H : SimpleGraph W} [Fintype W] (h : Fits H G univ B) : H ⊑ Gᶜ := by
  obtain ⟨f, i, _, g⟩ := h
  have inj : Function.Injective f := fun _ _ e => i (mem_univ _) (mem_univ _) e
  exact ⟨⟨⟨f,fun e => ⟨inj.ne e.ne, g _ (mem_univ _) _ (mem_univ _) e⟩⟩,inj⟩⟩

#print axioms size_no_isolates
#print axioms Fits.copy
end Bounds567
