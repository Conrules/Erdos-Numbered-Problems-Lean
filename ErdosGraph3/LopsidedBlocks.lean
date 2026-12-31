import ErdosGraph3.LopsidedDegree

/-!
# A factor of two in the symmetric criterion

Splitting each forbidden block into its two constant assignments
changes the sufficient condition from e b d ≤ 2^(b-1) to e b d ≤ 2^b
for block size b and maximum variable degree d.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

variable {D : Finset (Finset V)}

lemma block_budget (hb : 0 < b) (hd : 0 < d)
    (h : exp 1*(b+1:ℝ)*d ≤ 2^(b+1)) :
    exp 1*((↑((b+1)*(d-1)+1):ℝ)+1) ≤ 2^(b+1) := by
  have g : (b+1)*(d-1)+1+1 ≤ (b+1)*d := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have : b+1 ≤ (b+1)*d := Nat.le_mul_of_pos_right _ hd
    omega
  have u : (↑((b+1)*(d-1)+1):ℝ)+1 ≤ (b+1:ℝ)*d := by exact_mod_cast g
  exact (mul_le_mul_of_nonneg_left u (exp_pos 1).le).trans (by rwa [←mul_assoc])

theorem blocks (h : Local.System D b d) (sub : ∀ X ∈ D, X ⊆ S)
    (hb : 0 < b) (hd : 0 < d) (w : exp 1*(b+1:ℝ)*d ≤ 2^(b+1)) :
    ∃ c : V → Bool, ∀ X ∈ D, ∀ z, ¬∀ x ∈ X, c x = z := by
  obtain ⟨T,i⟩ := coloring (regular h sub) (Nat.succ_pos _) (block_budget hb hd w)
  refine ⟨fun x => decide (x ∈ T),?_⟩
  intro X j z e
  apply (mem_good.mp i).2 (X,z) (mem_product.mpr ⟨j,mem_univ z⟩)
  intro x a
  change x ∈ T ↔ z = true
  rw [←e x a]
  simp

#print axioms block_budget
#print axioms blocks
end RamseyGaps.Lopsided
