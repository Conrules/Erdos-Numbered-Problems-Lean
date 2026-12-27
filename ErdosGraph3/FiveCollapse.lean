import ErdosGraph3.FiveSlots

/-!
# Separating actual rainbow copies from degeneracies

When two positions represent the same vertex, every common
neighbour in the selected edge list represents it as well. This
reduces a potentially large case analysis to the finite fibre lemma.
-/

namespace Bounds811.Five
open Finset
open scoped Classical
variable {V : Type*} {m d : ℕ} {c : V → V → C m} {k : Host}

def Host.Rainbow (k : Host) (c : V → V → C m) (u : Pos → V) :=
  (k.edges.map fun e => c (u e.1) (u e.2)).Nodup

def Host.Witness (k : Host) (c : V → V → C m) (v : Slots V) :=
  ∃ σ : Pos → Pos, Function.Injective σ ∧ Function.Injective (node v ∘ σ) ∧
    k.Rainbow c (node v ∘ σ)

def allEqual : Slots V → Prop
  | (x,y,z,u,v) => x = y ∧ x = z ∧ x = u ∧ x = v

def crossEqual : Slots V → Prop
  | (x,y,z,u,v) => x = u ∨ x = v ∨ y = u ∨ y = v ∨ z = u ∨ z = v

private theorem collapse_of_const {v : Slots V} {σ : Pos → Pos}
    (hs : Function.Injective σ) (x : V) (hx : ∀ i, node v (σ i) = x) :
    allEqual v := by
  have h (j : Pos) : node v j = x := by
    obtain ⟨t,rfl⟩ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hs,rfl⟩ |>.2 j
    exact hx t
  rcases v with ⟨a,b,c,u,w⟩
  exact ⟨(h 0).trans (h 1).symm,(h 0).trans (h 2).symm,
    (h 0).trans (h 3).symm,(h 0).trans (h 4).symm⟩

private theorem collapse_of_pair {v : Slots V} {σ : Pos → Pos}
    (a : Host.Aligned σ) {j : Pos} (hj : j = 3 ∨ j = 4)
    (he : node v (σ 2) = node v (σ j)) : crossEqual v := by
  have r : σ j = 3 ∨ σ j = 4 := by
    rcases hj with rfl|rfl
    · exact a.2.1
    · exact a.2.2
  rcases v with ⟨x,y,z,u,v⟩
  rcases a.1 with h|h|h <;> rcases r with l|l <;>
    rw [h,l] at he <;> simp only [node] at he <;> unfold crossEqual <;> tauto

variable [Fintype V]

private theorem colour_of_pair (h : Balanced c d) {v : Slots V} {l : Labels m}
    (p : (model h).weight v l ≠ 0) (σ : Pos → Pos) (i j : Pos)
    (ne : node v (σ i) ≠ node v (σ j)) :
    (tint l ∘ relabel σ) (ordered i j) = c (node v (σ i)) (node v (σ j)) := by
  rcases le_total i j with lt|lt
  · rw [ordered,min_eq_left lt,max_eq_right lt]
    exact reads h v l p _ _ ne
  · rw [ordered,min_eq_right lt,max_eq_left lt,h.symm]
    exact reads h v l p _ _ ne.symm

private theorem closed_preimage (h : Balanced c d) {v : Slots V} {l : Labels m}
    (p : (model h).weight v l ≠ 0) (σ : Pos → Pos)
    (nd : (k.edges.map (tint l ∘ relabel σ)).Nodup) (x : V) :
    k.Closed (univ.filter fun i => node v (σ i) = x) := by
  intro i hi j hj ij z a b
  have e := (mem_filter.mp hi).2
  have f := (mem_filter.mp hj).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra ne
  have m := colour_of_pair h p σ i z (by rw [e]; exact Ne.symm ne)
  have n := colour_of_pair h p σ j z (by rw [f]; exact Ne.symm ne)
  rw [e] at m
  rw [f] at n
  have y := List.inj_on_of_nodup_map nd a b (m.trans n.symm)
  rcases (ordered_eq i z j z).mp y with s|s
  · exact ij s.1
  · exact ij (s.1.trans s.2)

theorem Host.classify (h : Balanced c d) {v : Slots V} {l : Labels m}
    (p : (model h).weight v l ≠ 0) (s : k.signal l ≠ 0) :
    k.Witness c v ∨ allEqual v ∨ (k = .split ∧ crossEqual v) := by
  obtain ⟨σ,hs,a,nd⟩ := k.from_signal s
  by_cases good : Function.Injective (node v ∘ σ)
  · left
    refine ⟨σ,hs,good,?_⟩
    unfold Rainbow
    have eq : k.edges.map (tint l ∘ relabel σ) =
        k.edges.map fun e => c (node v (σ e.1)) (node v (σ e.2)) := by
      refine List.map_congr_left fun e he => ?_
      exact reads h v l p _ _ (good.ne (k.sorted _ he).ne)
    rwa [eq] at nd
  right
  unfold Function.Injective at good
  push Not at good
  obtain ⟨i,j,eq,ne⟩ := good
  let x := node v (σ j)
  let S := univ.filter fun z => node v (σ z) = x
  have two : 2 ≤ #S := by
    have sub : ({i,j} : Finset Pos) ⊆ S := by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,eq⟩
      · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    simpa [ne] using card_le_card sub
  rcases k.fibre S two (closed_preimage h p σ nd x) with big|⟨kind,small⟩
  · left
    exact collapse_of_const hs x fun z => (mem_filter.mp (show z ∈ S by simp [big])).2
  right
  refine ⟨kind,?_⟩
  have read (z) (hz : z ∈ S) : node v (σ z) = x := (mem_filter.mp hz).2
  rcases small with e|e
  · exact collapse_of_pair a (Or.inl rfl)
      ((read 2 (by simp [e])).trans (read 3 (by simp [e])).symm)
  · exact collapse_of_pair a (Or.inr rfl)
      ((read 2 (by simp [e])).trans (read 4 (by simp [e])).symm)

#print axioms Host.classify
end Bounds811.Five
