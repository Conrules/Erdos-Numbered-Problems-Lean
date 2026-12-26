import ErdosGraph3.BooksThreshold

/-!
# Partial duplication on the same ground set

Vertices in S have two independent copies and vertices outside S one.
Counting ordered adjacent pairs keeps the multiplicities explicit.
For a single extra vertex this is the twin-clone inequality used in
github.com/Foundation-0/math0/tree/main/studies/erdos-open-progress/erdos-600.
For partial duplication see also Juanfran Alcántara's proof in
github.com/juanfran/erdos-600-triangle-thresholds.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}

def arc (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

omit [Fintype V] in
theorem arc_comm (G : SimpleGraph V) (x y : V) : arc G x y = arc G y x := by
  simp only [arc,adj_comm]

theorem arc_degree (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ y, arc G x y = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  have a : ∀ y, arc G x y = if G.Adj x y then 1 else 0 := by
    intro y
    split <;> simp [arc, *]
  simp_rw [a]
  rw [← card_filter (fun y => G.Adj x y)]
  congr 1
  ext
  simp

theorem arc_sum (G : SimpleGraph V) : ∑ x, ∑ y, arc G x y = 2*#(edges G) := by
  simp_rw [arc_degree,edges_eq]
  exact G.sum_degrees_eq_twice_card_edges

def mark (S : Finset V) (x : V) : ℕ := if x ∈ S then 1 else 0

def proj (S : Finset V) : V ⊕ S → V := Sum.elim id Subtype.val

def copies (G : SimpleGraph V) (S : Finset V) := G.comap (proj S)

theorem lift_sum (S : Finset V) (f : V → ℕ) :
    ∑ a, f (proj S a) = ∑ x, (1+mark S x)*f x := by
  rw [Fintype.sum_sum_type]
  change ∑ x, f x + ∑ x : S, f x = _
  rw [← sum_subtype S (fun _ => Iff.rfl) f]
  simp only [mark,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib]
  rw [sum_ite_mem,univ_inter]

theorem copies_sum (G : SimpleGraph V) (S : Finset V) :
    2*#(edges (copies G S)) =
      ∑ x, ∑ y, (1+mark S x)*(1+mark S y)*arc G x y := by
  rw [← arc_sum]
  have e : ∀ a b, arc (copies G S) a b = arc G (proj S a) (proj S b) := by
    intro a b
    unfold arc
    simp [copies]
  simp_rw [e]
  rw [lift_sum S (fun x => ∑ b, arc G x (proj S b))]
  apply sum_congr rfl
  intro x _
  rw [lift_sum S (arc G x),mul_sum]
  exact sum_congr rfl fun y _ => (mul_assoc _ _ _).symm

theorem lifted_common (G : SimpleGraph V) (S : Finset V) (a b : V ⊕ S) :
    #(common (copies G S) a b) =
      #(common G (proj S a) (proj S b)) + #(common G (proj S a) (proj S b) ∩ S) := by
  let P := common G (proj S a) (proj S b)
  have e : common (copies G S) a b = univ.filter (fun z => proj S z ∈ P) := by
    ext z
    simp [P,copies]
  rw [e,card_filter,Fintype.sum_sum_type]
  change (∑ x, if x ∈ P then 1 else 0) + (∑ x : S, if (x:V) ∈ P then 1 else 0) =
    #P + #(P ∩ S)
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun x => if x ∈ P then 1 else 0),
    ← card_filter,← card_filter]
  congr 2
  · ext; simp
  · ext; simp [and_comm]

theorem Valid.copies_of_sparse (vg : Valid G r) (S : Finset V)
    (hs : ∀ ⦃x y⦄, G.Adj x y → #(common G x y ∩ S) ≤ 1) :
    Valid (copies G S) (r+1) := by
  refine valid_iff.mpr ?_
  intro a b ab
  have adj : G.Adj (proj S a) (proj S b) := ab
  rw [lifted_common]
  obtain ⟨p,q⟩ := valid_iff.mp vg adj
  have c := hs adj
  omega

theorem Valid.one_copy (vg : Valid G r) (x : V) : Valid (copies G {x}) (r+1) := by
  refine vg.copies_of_sparse _ ?_
  intro a b _
  exact (card_le_card inter_subset_right).trans_eq (card_singleton _)

end Bounds600
