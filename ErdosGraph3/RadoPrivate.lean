import ErdosGraph3.RadoLoss

/-!
# Coupling zero and one neighbour in an independent side

For an independent A of size k-r, let Z be the vertices in R with
zero neighbours in A. Let U_a be those whose only neighbour is a.
Both Z and U_a miss A without a. The independence number of their
union is at most r+1. Split U_a into two independent sides and use
the two cuts *inside* this smaller problem, keeping Z fixed.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A B R : Finset V} {k : ℕ}

theorem edges_comm (G : V → V → Prop) (R s : Finset V) : edges G R s = edges G s R := by
  have e : ∀ T S : Finset V, edges G T S = ∑ x ∈ T, ∑ y ∈ S, if Touch G x y then 1 else 0 := by
    intro T S
    simp only [edges,degree,rim,sum_boole,Nat.cast_id]
  rw [e,e s,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show Touch G y x ↔ Touch G x y from ⟨Touch.symm,Touch.symm⟩]

theorem Limited.parts (h : Limited G k s) (bs : B ⊆ s) (rs : R ⊆ s)
    (dis : Disjoint B R) (x : V) (ne : ∀ y ∈ B, Touch G x y) :
    4 * #R + 2*(k+1)* #B ≤ edges G R B + 4*k + 2*(k+1)*(2*k) := by
  obtain ⟨U,W,rfl',t,ui,wi⟩ := split_neighbours h.free x ne
  have sub : U ∪ W ⊆ s := rfl' ▸ bs
  obtain ⟨us,ws⟩ := union_subset_iff.mp sub
  rw [← rfl',edges_union G t,card_union_of_disjoint t]
  rw [← rfl',disjoint_union_left] at dis
  have f := h.cut us ui rs dis.1
  have g := h.cut ws wi rs dis.2
  have u := congrArg (fun z => 2*(k+1)*z) (Nat.sub_add_cancel (h.cap _ us ui))
  have w := congrArg (fun z => 2*(k+1)*z) (Nat.sub_add_cancel (h.cap _ ws wi))
  linarith only [f,g,u,w]

theorem silent_disjoint (G : V → V → Prop) (R A : Finset V) (a : V) :
    Disjoint (uniqueTo G R A a) (silent G R A) := by
  refine disjoint_left.mpr ?_
  intro y hy hz
  have z : #(rim G y A) = 0 := (mem_filter.mp hz).2
  rw [(mem_filter.mp hy).2,card_singleton] at z
  omega

theorem Limited.private_cap (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    {a : V} (ha : a ∈ A) :
    Limited G (k- #A+1) (uniqueTo G R A a ∪ silent G R A) := by
  refine ⟨h.free,?_⟩
  intro t ht it
  have tr : t ⊆ R := ht.trans (union_subset (filter_subset ..) (filter_subset ..))
  have no : ∀ y ∈ t, ∀ x ∈ A.erase a, ¬ Touch G y x := by
    intro y hy x hx e
    have n : x ∈ rim G y A := in_rim.mpr ⟨(mem_erase.mp hx).2,e⟩
    rcases mem_union.mp (ht hy) with p|p
    · rw [(mem_filter.mp p).2] at n
      exact (mem_erase.mp hx).1 (mem_singleton.mp n)
    · exact (card_pos.mpr ⟨_,n⟩).ne' (mem_filter.mp p).2
  have v := erase_subset a A
  have ind : Independent G (A.erase a) := fun _ hx _ hy => ia _ (v hx) _ (v hy)
  have b := h.enlarge (v.trans sub) (tr.trans rs) (dis.mono v tr) ind it no
  have := card_erase_add_one ha
  omega

theorem Limited.private_cut (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    {a : V} (ha : a ∈ A) {r : ℕ} (er : r = k- #A) :
    4 * #(silent G R A) + 2*(r+2)* #(uniqueTo G R A a) ≤
    edges G (silent G R A) (uniqueTo G R A a) + 4*(r+1)*(r+3) := by
  have v := h.private_cap sub ia rs dis ha
  rw [← er] at v
  have about : ∀ y ∈ uniqueTo G R A a, Touch G a y := by
    intro y hy
    have e : rim G y A = {a} := (mem_filter.mp hy).2
    have p : a ∈ rim G y A := e.symm ▸ mem_singleton_self a
    exact (in_rim.mp p).2.symm
  have c := v.parts subset_union_left subset_union_right (silent_disjoint G R A a) a about
  linarith only [c]

#print axioms Limited.private_cut
end Bounds112
