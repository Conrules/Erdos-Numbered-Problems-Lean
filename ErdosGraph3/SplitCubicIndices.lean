import ErdosGraph3.SplitCubicBinomial

/-!
# Common and private copies in a signed moment

All q factors use the same m marked copies. Each also uses
its own r unmarked copies. Their m+r active positions embed
into the same array of length m+qr.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {H : Type} [Fintype H] {m r q : ℕ}

abbrev Idx (m r : ℕ) := Fin m ⊕ Fin r
abbrev Total (m r q : ℕ) := Fin m ⊕ (Fin q × Fin r)

def common (m r : ℕ) : Finset (Idx m r) := univ.map Function.Embedding.inl

def slot (m r : ℕ) (a : Fin q) : Idx m r ↪ Total m r q :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun i => (a,i),fun _ _ e => congrArg Prod.snd e⟩

theorem common_size (m r : ℕ) : (common m r).card = m := by
  simp [common]

theorem idx_size (m r : ℕ) : Fintype.card (Idx m r) = m+r := by
  simp [Idx]

theorem total_size (m r q : ℕ) : Fintype.card (Total m r q) = m+q*r := by
  simp [Total]

theorem part_left (i : Fin m) (r : ℕ) (t : ℝ) :
    part (common m r) (.inl i) t = (t-1)/2 := by
  rw [part,if_pos (show Sum.inl i ∈ common m r from mem_map.mpr ⟨i,mem_univ _,rfl⟩)]

theorem part_right (j : Fin r) (m : ℕ) (t : ℝ) :
    part (common m r) (.inr j) t = (t+1)/2 := by
  rw [part,if_neg]
  intro h
  obtain ⟨i,_,e⟩ := mem_map.mp h
  exact Sum.inl_ne_inr e

def strip (a : Fin q) (v : H → ℝ) (u : Total m r q → H) :=
  ∏ i, part (common m r) i (v (u (slot m r a i)))

omit [Fintype H] in
theorem strip_eq (a : Fin q) (v : H → ℝ) (u : Total m r q → H) :
    strip a v u = (∏ i : Fin m, (v (u (.inl i)) - 1)/2) *
      ∏ j : Fin r, (v (u (.inr (a,j))) + 1)/2 := by
  rw [strip,Fintype.prod_sum_type]
  simp only [part_left,part_right]
  rfl

#print axioms common_size
#print axioms total_size
#print axioms strip_eq
end Bounds562.Cubic
