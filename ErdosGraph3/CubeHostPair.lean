import ErdosGraph3.CubeHostException

/-!
# When two endpoints both need compensation

In a six-edge block between triples without a witness
in either direction, every row and column has exactly two
edges. The three missing positions form a matching. With
outside witnesses this would complete a cube.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

lemma row_two (r : #(part f i) = 3) (s : #(part f j) = 3)
    (nj : i ∉ witnesses G f j) (e : 6 ≤ block G f i j) :
    ∀ x ∈ part f i, #(into G x (part f j)) = 2 := by
  have a (x : V) (h : x ∈ part f i) : #(into G x (part f j)) ≤ 2 := by
    by_contra! z
    have w : into G x (part f j) = part f j :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact nj (mem_witnesses.mpr ⟨x,mem_part.mp h,fun y hy =>
      (mem_into.mp (w.symm ▸ hy : y ∈ into G x (part f j))).1⟩)
  apply (sum_eq_sum_iff_of_le a).mp
  refine le_antisymm (sum_le_sum a) ?_
  rw [sum_const,smul_eq_mul,r]
  exact e

omit [Fintype U] in
lemma unique_miss (s : #B = 3) (h : #(into G a B) = 2) :
    ∃ x ∈ B, ∀ y ∈ B, ¬G.Adj a y ↔ y = x := by
  have t : #(B \ into G a B) = 1 := by
    rw [card_sdiff_of_subset (show into G a B ⊆ B from inter_subset_right),s,h]
  obtain ⟨x,hx⟩ := card_eq_one.mp t
  refine ⟨x,(mem_sdiff.mp (hx.symm ▸ mem_singleton_self x : x ∈ B \ into G a B)).1,?_⟩
  intro y hy
  simpa [hy] using (show y ∈ B \ into G a B ↔ y = x by rw [hx,mem_singleton])

omit [Fintype U] in
lemma different_misses (r : #A = 3) (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (d : #(into G x A) = 2) (p : ¬G.Adj a x) (q : ¬G.Adj b x) : False := by
  obtain ⟨y,_,t⟩ := unique_miss r d
  exact ab (((t _ ha).mp (fun e => p e.symm)).trans
    ((t _ hb).mp (fun e => q e.symm)).symm)

lemma paired_six (ij : i ≠ j) (r : #(part f i) = 3) (s : #(part f j) = 3)
    (ni : j ∉ witnesses G f i) (nj : i ∉ witnesses G f j)
    (e : 6 ≤ block G f i j) (p : outside G f j i y) (q : outside G f i j z)
    (yz : y ≠ z) : Q3 ⊑ G := by
  have m := row_two r s nj e
  have n := row_two s r ni ((swap_block G f i j) ▸ e : 6 ≤ block G f j i)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(part f i) by omega)
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := triple r ha
  obtain ⟨u,hu,t⟩ := unique_miss s (m a ha)
  obtain ⟨v,hv,w⟩ := unique_miss s (m b hb)
  obtain ⟨l,hl,k⟩ := unique_miss s (m c hc)
  have uv : u ≠ v := fun h => different_misses r ha hb ab (n u hu)
    ((t _ hu).mpr rfl) ((w _ hu).mpr h)
  have ul : u ≠ l := fun h => different_misses r ha hc ac (n u hu)
    ((t _ hu).mpr rfl) ((k _ hu).mpr h)
  have vl : v ≠ l := fun h => different_misses r hb hc bc (n v hv)
    ((w _ hv).mpr rfl) ((k _ hv).mpr h)
  exact complete_six (exclude ij) ha hb hc ab ac bc hu hv hl uv ul vl
    (of_not_not (fun h => uv ((t _ hv).mp h).symm))
    (of_not_not (fun h => ul ((t _ hl).mp h).symm))
    (of_not_not (fun h => uv ((w _ hu).mp h)))
    (of_not_not (fun h => vl ((w _ hl).mp h).symm))
    (of_not_not (fun h => ul ((k _ hu).mp h)))
    (of_not_not (fun h => vl ((k _ hv).mp h))) p.2 q.2
    (fun u => p.1 (mem_part.mp u)) (fun u => q.1 (mem_part.mp u)) yz

#print axioms row_two
#print axioms unique_miss
#print axioms paired_six
end Bounds576.Host
