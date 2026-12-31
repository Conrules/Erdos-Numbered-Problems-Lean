import ErdosGraph3.BicliqueMatrixAvoid

/-!
# Order of counting

Sum over the choice of a rows first and isolate the contribution
of each single column as a function of its weight.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

lemma residual (i : W) (l : H ∈ X.powersetCard a) (f : ∀ x ∈ H, A x i) :
    (∑ x ∈ X \ H, entry A x i) = (#(ones A X i):ℝ) - a := by
  obtain ⟨p,v⟩ := mem_powersetCard.mp l
  have q : H ⊆ ones A X i := fun x j => mem_filter.mpr ⟨p j,f x j⟩
  have m : {x ∈ X \ H | A x i} = ones A X i \ H := by
    ext x
    simp only [ones,mem_filter,mem_sdiff]
    tauto
  simp only [entry,←sum_filter,m,card_sdiff_of_subset q,sum_const,nsmul_eq_mul,mul_one]
  rw [Nat.cast_sub (card_le_card q),v]

lemma contribution (z : ℝ) (l : H ∈ X.powersetCard a) (Y : Finset W) (A : V → W → Prop) :
    edges A (X \ H) (active A Y H) - z*#(active A Y H) =
    ∑ i ∈ Y, if H ⊆ ones A X i then (#(ones A X i):ℝ) - a - z else 0 := by
  have p := (mem_powersetCard.mp l).1
  have e : active A Y H = {i ∈ Y | H ⊆ ones A X i} := by
    ext i
    simp only [active,mem_filter]
    refine and_congr_right fun _ => ⟨fun f x j => mem_filter.mpr ⟨p j,f _ j⟩,?_⟩
    exact fun f x j => (mem_filter.mp (f j)).2
  rw [←sum_filter,←e,edges]
  unfold Rows.count
  rw [sum_comm,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm z]
  exact congrArg (· - (#(active A Y H):ℝ)*z)
    (sum_congr rfl fun i j => residual _ l (mem_filter.mp j).2)

def term (a : ℕ) (z : ℝ) (m : ℕ) := (m.choose a:ℝ) * (m-a-z)

theorem by_column (A : V → W → Prop) (X : Finset V) (i : W) (a : ℕ) (z : ℝ) :
    (∑ H ∈ X.powersetCard a, if H ⊆ ones A X i then (#(ones A X i):ℝ) - a - z else 0) =
      term a z #(ones A X i) := by
  have f : ones A X i ⊆ X := filter_subset _ _
  have e : {H ∈ X.powersetCard a | H ⊆ ones A X i} = (ones A X i).powersetCard a := by
    ext H
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun j => ⟨j.2,j.1.2⟩,fun j => ⟨⟨j.1.trans f,j.2⟩,j.1⟩⟩
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,card_powersetCard,term]
#print axioms residual
#print axioms contribution
#print axioms by_column
end Bounds560.Matrix
