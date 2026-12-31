import ErdosGraph3.HyperRamseyBlocks

/-!
# Entropy criterion for two-colourings of uniform hypergraphs

Each colour occupies strictly more than the specified fraction of
the edges of every induced k-set. All finite bounds use natural logs.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Bounds563.Entropy RamseyGaps.Local

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {r k m n b : ℕ} {α : ℝ}

def share (r : ℕ) (c : Finset V → Bool) (z : Bool) (Q : Finset V) :=
  #((Q.powersetCard r).filter (fun E => c E = z))

def paint (T : Finset (Finset V)) (E : Finset V) : Bool := decide (E ∈ T)

theorem counted (T : Finset (Finset V)) (Q : Finset V) (r : ℕ) :
    share r (paint T) true Q = #(T ∩ Q.powersetCard r) ∧
    share r (paint T) false Q = #(Q.powersetCard r \ T) := by
  constructor <;> apply congrArg Finset.card <;> ext E <;> simp [paint,and_comm]

theorem local_coloring (P : Finset V)
    (a : 0 ≤ α) (q : α ≤ 1/2) (k2 : 2 ≤ k.choose r)
    (h : 2*exp 1*(k.choose r:ℝ)*((#P-r).choose (k-r):ℝ) ≤ exp (k.choose r * rate α)) :
    ∃ c : Finset V → Bool, ∀ Q ⊆ P, #Q = k →
      ∀ z, α * (k.choose r:ℝ) < share r c z Q := by
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.choose r ≠ 0)
  rw [e,Nat.cast_succ] at h
  obtain ⟨T,_,w⟩ := Bounds563.Tail.local_balance a q (by omega : 0 < b)
    (system_of_blocks P e) h (P.powersetCard r)
  refine ⟨paint T,?_⟩
  intro Q i j z
  have v := w (Q.powersetCard r) (mem_image.mpr ⟨Q,mem_powersetCard.mpr ⟨i,j⟩,rfl⟩)
    (fun _ l => mem_powersetCard.mpr ⟨(mem_powersetCard.mp l).1.trans i,
      (mem_powersetCard.mp l).2⟩)
  rw [card_powersetCard,j] at v
  have t : (fun u v : Finset V => Classical.propDecidable (u = v)) =
      (@Finset.decidableEq V (fun u v => Classical.propDecidable (u = v))) := Subsingleton.elim _ _
  rw [t] at v
  cases z
  · rw [(counted T Q r).2]
    exact v.2
  · rw [(counted T Q r).1]
    exact v.1

#print axioms counted
#print axioms local_coloring
end Bounds562
