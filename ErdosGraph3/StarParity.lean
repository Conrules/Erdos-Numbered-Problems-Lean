import ErdosGraph3.StarMatrix

/-!
# Edges that do not belong to triangles

At each vertex all the other incident edges pair off, since the
graph contains no four-cycle. The unpaired incident edges are
exactly those also present in the defect graph.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {m r : ℕ} {x y : V}

theorem paired_even (h : ∀ y ∈ S, ∃! z, z ∈ S ∧ G.Adj y z) : Even #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    obtain ⟨b,⟨hb,e⟩,_⟩ := h a ha
    let T := (S.erase a).erase b
    have i : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset ha)
    have j : b ∈ S.erase a := mem_erase.mpr ⟨e.ne.symm,hb⟩
    have p : #S = #T+2 := by
      dsimp [T]
      have u := card_erase_add_one ha
      have v := card_erase_add_one j
      omega
    rw [p]
    refine Even.add (ih T i ?_) (by decide)
    intro y hy
    obtain ⟨yb,ya,ys⟩ : y ≠ b ∧ y ≠ a ∧ y ∈ S := by simpa [T] using hy
    obtain ⟨z,⟨zs,yz⟩,uniq⟩ := h y ys
    have za : z ≠ a := by
      intro a'
      subst z
      exact yb ((h a ha).unique ⟨ys,yz.symm⟩ ⟨hb,e⟩)
    have zb : z ≠ b := by
      intro b'
      subst z
      exact ya ((h b hb).unique ⟨ys,yz.symm⟩ ⟨ha,e.symm⟩)
    refine ⟨z,⟨mem_erase.mpr ⟨zb,mem_erase.mpr ⟨za,zs⟩⟩,yz⟩,?_⟩
    exact fun _ hw => uniq _ ⟨i.1 hw.1,hw.2⟩

variable [Fintype V] [DecidableRel G.Adj]

def unpaired (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  G.neighborFinset x ∩ (gap G).neighborFinset x

@[simp] theorem mem_unpaired : y ∈ unpaired G x ↔ G.Adj x y ∧ (gap G).Adj x y := by
  simp [unpaired]

theorem Near.bound (h : Near G m r) (x : V) : #(unpaired G x) ≤ r := by
  have a : #(unpaired G x) ≤ #((gap G).neighborFinset x) := card_le_card inter_subset_right
  rwa [card_neighborFinset_eq_degree,h.missing] at a

theorem Near.parity (h : Near G m r) (x : V) :
    ∃ k : ℕ, #(unpaired G x) + 2*k = m+1 := by
  let S := G.neighborFinset x \ unpaired G x
  have mem (y : V) : y ∈ S ↔ G.Adj x y ∧ ¬ (gap G).Adj x y := by
    simp only [S,mem_sdiff,mem_neighborFinset,mem_unpaired]
    tauto
  have p : Even #S := by
    apply paired_even (G := G)
    intro y hy
    obtain ⟨xy,n⟩ := (mem y).mp hy
    rw [gap_iff] at n
    push Not at n
    obtain ⟨z,xz,yz⟩ := n xy.ne
    have zs : z ∈ S := (mem z).mpr ⟨xz,fun a => (gap_iff.mp a).2 y xy yz.symm⟩
    exact ⟨z,⟨zs,yz⟩,fun _ g => h.thin xy.ne ((mem _).mp g.1).1 g.2 xz yz⟩
  obtain ⟨k,hk⟩ := p
  refine ⟨k,?_⟩
  have sub : unpaired G x ⊆ G.neighborFinset x := inter_subset_left
  have e : #S + #(unpaired G x) = m+1 := by
    rw [show #S = #(G.neighborFinset x \ unpaired G x) by rfl,
      card_sdiff_add_card_eq_card sub,card_neighborFinset_eq_degree,h.red]
  omega

#print axioms Near.parity
end Bounds552
