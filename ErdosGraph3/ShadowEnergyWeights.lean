import ErdosGraph3.ShadowEnergyBase

/-!
# Multiplicities of the other vertices in a collection of links

Each vertex occurs at most h times at any one root, even
when the same edge is represented by several of its vertices.
Exchanging the root with an endpoint recovers h copies of
every incident shadow edge.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

abbrev order (V : Type*) [Fintype V] : ℝ := Fintype.card V

lemma order_nn (V : Type*) [Fintype V] : 0 ≤ order V := Nat.cast_nonneg _

lemma mass_le (A : Finset V) : mass A ≤ order V := by exact_mod_cast card_le_univ A

lemma sum_set (A : Finset V) (f : V → ℝ) :
    ∑ x ∈ A, f x = ∑ x, if x ∈ A then f x else 0 := by
  rw [← sum_filter]
  simp

def times (B : V → V → Finset V) (i : V) (S : Finset V) (y : V) :=
  mass (S.filter fun x => y ∈ B i x)

def support (B : V → V → Finset V) (i : V) (S : Finset V) := S.biUnion (B i)

omit [Fintype V] in
lemma System.times_le (b : System G B h κ) (i : V) (S : Finset V) (y : V) :
    times B i S y ≤ h := by
  apply le_trans _ (b.bound i y)
  unfold times mass
  exact_mod_cast card_le_card (show S.filter (fun x => y ∈ B i x) ⊆ B i y from
    fun x a => (b.rotate i x y).mp (mem_filter.mp a).2)

omit [Fintype V] in
lemma times_zero (a : y ∉ support B i S) : times B i S y = 0 := by
  have e : S.filter (fun x => y ∈ B i x) = ∅ :=
    eq_empty_of_forall_notMem fun x t => a (mem_biUnion.mpr ⟨x,mem_filter.mp t⟩)
  simp [times,e,mass]

lemma count_weight (B : V → V → Finset V) (i : V) (S : Finset V) (u : V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ B i x, u y = ∑ y, times B i S y * u y := by
  simp_rw [sum_set (B i _)]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

lemma System.exchange (b : System G B h κ) (x : V) (u : V → ℝ) :
    ∑ i, ∑ y ∈ B i x, u y = ∑ y, h * unitAt G.Adj x y * u y := by
  simp_rw [b.swap _ x]
  rw [count_weight]
  refine sum_congr rfl fun y _ => ?_
  have p : univ.filter (fun i => y ∈ B x i) = B x y := by
    ext i
    simp only [mem_filter,mem_univ,true_and,b.rotate x i y]
  rw [times,p,b.degree]

#print axioms System.times_le
#print axioms times_zero
#print axioms count_weight
#print axioms System.exchange
end Bounds1178.Energy
