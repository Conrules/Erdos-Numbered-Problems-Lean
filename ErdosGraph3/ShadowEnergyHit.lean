import ErdosGraph3.ShadowEnergyLoad

/-!
# Avoiding columns already used

The exchange identity bounds the total multiplicity of hits
on an arbitrary forbidden column set C.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def hit (B : V → V → Finset V) (C : Finset V) (i x : V) :=
  ∑ y ∈ B i x, if y ∈ C then (1:ℝ) else 0

omit [Fintype V] in
lemma hit_nn (B : V → V → Finset V) (C : Finset V) (i x : V) : 0 ≤ hit B C i x :=
  sum_nonneg fun y _ => by split <;> simp

omit [Fintype V] in
lemma hit_one (t : ¬Disjoint (B i x) C) : 1 ≤ hit B C i x := by
  obtain ⟨y,a,c⟩ := not_disjoint_iff.mp t
  rw [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show 1 ≤ #((B i x).filter (· ∈ C)) from
    card_pos.mpr ⟨y,mem_filter.mpr ⟨a,c⟩⟩)

lemma System.hit_small (b : System G B h κ) (C : Finset V) (x : V) :
    ∑ i, hit B C i x ≤ h * mass C := by
  unfold hit
  rw [b.exchange x (fun y => if y ∈ C then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  rw [show univ.filter (fun y => y ∈ C) = C by ext; simp]
  exact (sum_le_sum (s := C) fun y _ =>
    mul_le_of_le_one_right (Nat.cast_nonneg h : (0:ℝ) ≤ h) (unit_le G x y)).trans
      (by simp [mass,mul_comm])

lemma System.hit_bound (b : System G B h κ) (C A : Finset V) :
    ∑ i, ∑ x ∈ A, hit B C i x ≤ h * mass C * mass A := by
  rw [sum_comm]
  exact (sum_le_sum (s := A) fun x _ => b.hit_small C x).trans
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

#print axioms hit_one
#print axioms System.hit_bound
end Bounds1178.Energy
