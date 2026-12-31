import ErdosGraph3.CubeHostGain

/-!
# The exact host extremal number

For a symmetric relation with at most one common neighbour
of distinct base vertices and at least three off-diagonal
neighbours per vertex, the completed lift has the largest
number of edges among all supported cube-free graphs, for
each prescribed selection of triple fibres.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}
  {sym : ∀ ⦃x y⦄, R x y → R y x}

variable [LinearOrder S]

variable [Fintype U]

omit [Fintype U] in
lemma ordinary_entry (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (x y : U × Bool) :
    mark (filled S sym).Adj (.inl x) (.inl y) = ordMark S sym x y := by
  simp [ordMark,mark,liftGraph,filled,accepts]

theorem exact_size (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x) :
    2*(filled S sym).edgeSet.ncard + bill R S =
      4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) := by
  have g := parts (filled S sym) independent
  simp only [ordinary_entry] at g
  change 2*(filled S sym).edgeSet.ncard =
    (∑ x, ∑ y, ordMark S sym x y) + 2*∑ i : S, ∑ x, enlarged sym i x at g
  have k := sum_congr (s₁ := univ) rfl fun (i : S) _ => total_gain sym i
  rw [sum_add_distrib,self_fee] at k
  have h := sum_congr (s₁ := univ) rfl fun (i : S) _ => extra_degree sym i
  have t : (∑ i : S, count R i.val) = ∑ i ∈ S, count R i := sum_attach S (count R)
  rw [sum_add_distrib,← Finset.mul_sum,t] at h
  have u := bill_eq R S
  unfold loops at u
  linarith only [g,k,h,sum_toll (S := S) sym,ordinary S sym,u]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {f : V → U}

theorem maximal (deg : ∀ i, 3 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    G.edgeSet.ncard ≤ (filled S sym).edgeSet.ncard := by
  have a := bound deg sym H no
  have b := exact_size S sym
  omega

theorem optimum (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (thin : Thin R) (deg : ∀ i, 3 + mark R i i ≤ count R i) :
    IsGreatest {m : ℕ | ∃ G : SimpleGraph (Point S),
      Supported G base S R ∧ ¬Q3 ⊑ G ∧ m = G.edgeSet.ncard}
      (filled S sym).edgeSet.ncard := by
  refine ⟨⟨filled S sym,filled_support S sym,filled_free S sym thin,rfl⟩,?_⟩
  rintro _ ⟨G,H,no,rfl⟩
  exact maximal deg sym H no

#print axioms exact_size
#print axioms maximal
#print axioms optimum
end Bounds576.Host
