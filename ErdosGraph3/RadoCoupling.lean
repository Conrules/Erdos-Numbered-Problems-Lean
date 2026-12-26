import ErdosGraph3.RadoPrivate

/-!
# Summing the private cuts

Write z for |Z|, u for the number with a unique neighbour, and H for
the degree deficit on Z at independence bound r. The private sets
are pairwise disjoint. Adding the internal degrees of Z to its
outgoing edge count gives at most 2k z. After cancellation,

    2 |A| z + 2(r+2)u <= H + 4 |A| (r+1)(r+3).

This couples two formerly separate bounds. In particular one cannot
in general maximize z and u independently.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A R : Finset V} {k : ℕ}

theorem private_disjoint (G : V → V → Prop) (R A : Finset V) :
    (A : Set V).PairwiseDisjoint (uniqueTo G R A) := by
  intro a _ b _ ne
  refine disjoint_left.mpr fun y hy hz => ne ?_
  have e : rim G y A = {a} := (mem_filter.mp hy).2
  have f : rim G y A = {b} := (mem_filter.mp hz).2
  simpa using e.symm.trans f

theorem private_all (G : V → V → Prop) (R A : Finset V) :
    {y ∈ R | degree G y A = 1} = A.biUnion (uniqueTo G R A) := by
  ext y
  constructor
  · intro hy
    obtain ⟨yr,d⟩ := mem_filter.mp hy
    obtain ⟨a,ha⟩ := card_eq_one.mp d
    have ar : a ∈ rim G y A := ha.symm ▸ mem_singleton_self a
    exact mem_biUnion.mpr ⟨a,(in_rim.mp ar).1,mem_filter.mpr ⟨yr,ha⟩⟩
  · intro hy
    obtain ⟨a,_,t⟩ := mem_biUnion.mp hy
    obtain ⟨yr,e⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨yr,card_eq_one.mpr ⟨a,e⟩⟩

theorem Limited.private_edges (h : Limited G k s) (rs : R ⊆ s) (A : Finset V) :
    (∑ a ∈ A, edges G (silent G R A) (uniqueTo G R A a)) +
      edges G (silent G R A) (silent G R A) ≤ 2*k* #(silent G R A) := by
  let U := A.biUnion (uniqueTo G R A)
  let Z := silent G R A
  have us : U ⊆ s := by
    rw [show U = _ from (private_all G R A).symm]
    exact (filter_subset ..).trans rs
  have zs : Z ⊆ s := (filter_subset ..).trans rs
  have dis : Disjoint U Z := by
    refine disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨a,_,t⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (silent_disjoint G R A a) t hz
  have b : (∑ a ∈ A, edges G Z (uniqueTo G R A a)) = edges G Z U := by
    rw [edges_comm G Z U,edges,show U = A.biUnion (uniqueTo G R A) from rfl,
      sum_biUnion (private_disjoint G R A)]
    exact sum_congr rfl fun a _ => edges_comm G Z (uniqueTo G R A a)
  rw [b,← edges_union G dis]
  have d : edges G Z (U ∪ Z) ≤ edges G Z s :=
    sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (union_subset us zs))
  exact d.trans (by simpa only [zero_mul,mul_zero,add_zero] using h.initial Z zs)

theorem Limited.coupled (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    {r : ℕ} (er : r = k- #A) :
    2* #A * #(silent G R A) + 2*(r+2)* #{y ∈ R | degree G y A = 1} ≤
      deficit G r (silent G R A) + 4* #A*(r+1)*(r+3) := by
  have t := sum_le_sum (s := A) fun a ha => h.private_cut sub ia rs dis ha er
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,← mul_sum,← card_biUnion (private_disjoint G R A),← private_all] at t
  have z := h.silent_limit sub ia rs dis
  rw [← er] at z
  have size : r + #A = k := er ▸ Nat.sub_add_cancel (h.cap A sub ia)
  have p := congrArg (fun i => i * #(silent G R A)) size
  linarith only [p,z.deficit_sum,t,h.private_edges rs A]

#print axioms Limited.coupled
end Bounds112
