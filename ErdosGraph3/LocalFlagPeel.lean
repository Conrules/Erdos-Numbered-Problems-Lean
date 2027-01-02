import ErdosGraph3.LocalFlagBoard

/-!
# Local density inside a non-neighbourhood

A vertex adds no edges to its non-neighbours. Each
restriction therefore shortens the local test by one
without reducing its edge requirement.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

def Dense (G : SimpleGraph V) (S : Finset V) (p q : ℕ) :=
  ∀ A ⊆ S, #A = p → q ≤ #(edges G A)

lemma shrink (h : Dense G S (p+1) q) (i : x ∈ S) : Dense G (near Gᶜ S x) p q := by
  intro A r t
  have b : ∀ y ∈ A, (Gᶜ).Adj x y := fun _ j => (mem_near.mp (r j)).2
  have z := disjoint_tip b
  have d : near G (insert x A) x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y j
    obtain ⟨v,w⟩ := mem_near.mp j
    exact (b y ((mem_insert.mp v).resolve_left w.ne.symm)).2 w
  have l := Bounds667.remove G (mem_insert_self x A)
  rw [deg,d,card_empty,zero_add,erase_insert z] at l
  rw [l]
  exact h _ (insert_subset i (r.trans (fun _ j => (mem_near.mp j).1))) (by rw [card_insert_of_notMem z,t])

theorem power (w : t.choose 2 < q) (v : 1 ≤ k) (g : Limited G S k)
    (h : Dense G S (t+d) q) : #S ≤ (t+1)*(2*k)^d := by
  induction d generalizing S with
  | zero =>
    rw [pow_zero,mul_one]
    by_contra! u
    obtain ⟨A,i,j⟩ := exists_subset_card_eq (by omega : t ≤ #S)
    have a := h A i j
    have b := Bounds667.split G A
    rw [j] at b
    omega
  | succ d ih =>
    have c : Limited (Gᶜ)ᶜ S k := by rwa [compl_compl]
    have R (x) (i : x ∈ S) : deg Gᶜ S x < (t+1)*(2*k)^d+1 :=
      Nat.lt_succ_of_le (ih (g.restrict (fun _ j => (mem_near.mp j).1)) (shrink h i))
    have u : 1 ≤ (t+1)*(2*k)^d := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by omega) _)
    apply (greedy c R).trans
    rw [pow_succ]
    linarith only [Nat.mul_le_mul_left k u]

#print axioms shrink
#print axioms power
end Bounds667.Flags
