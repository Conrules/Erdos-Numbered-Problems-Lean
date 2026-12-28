import ErdosGraph3.CubeSpin
import ErdosGraph3.CubeFlips

/-!
# Real Walsh characters of a finite Boolean cube

A mask tests the parity of its intersection with the zero bits.
This differs from the one-bit convention by a fixed sign, which
does not change any of the partitions. Everything is expressed
using the same uniform law as the graph estimates.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {i : V} {S T : Finset V}

def walsh (S x : Finset V) : ℝ := ∏ a ∈ S, spin a x

@[simp] theorem walsh_empty (x : Finset V) : walsh ∅ x = 1 := by simp [walsh]

theorem walsh_sq (S x : Finset V) : walsh S x * walsh S x = 1 := by
  rw [walsh,← prod_mul_distrib]
  exact prod_eq_one fun a _ => by unfold spin; split <;> norm_num

theorem walsh_abs (S x : Finset V) : |walsh S x| = 1 := by
  have e : |walsh S x|^2 = 1 := by rw [sq_abs,sq,walsh_sq]
  nlinarith only [e,abs_nonneg (walsh S x)]

theorem walsh_mul (S T x : Finset V) :
    walsh S x * walsh T x = walsh (flips S T) x := by
  have l : walsh S x = walsh (S ∩ T) x * walsh (S \ T) x :=
    (prod_inter_mul_prod_sdiff S T (fun a => spin a x)).symm
  have r : walsh T x = walsh (S ∩ T) x * walsh (T \ S) x := by
    rw [inter_comm]
    exact (prod_inter_mul_prod_sdiff T S (fun a => spin a x)).symm
  have d : Disjoint (T \ S) (S \ T) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have w : walsh (flips S T) x = walsh (T \ S) x * walsh (S \ T) x :=
    prod_union d
  rw [l,r,w,mul_mul_mul_comm,walsh_sq,one_mul,mul_comm]

theorem walsh_out (u : i ∉ S) (x : Finset V) : walsh S (toggle i x) = walsh S x :=
  prod_congr rfl (fun a ha => spin_other (show a ≠ i from fun e => u (e ▸ ha)) x)

theorem walsh_in (u : i ∈ S) (x : Finset V) : walsh S (toggle i x) = -walsh S x := by
  have e (y : Finset V) : walsh S y = spin i y * walsh (S.erase i) y :=
    (mul_prod_erase S (fun a => spin a y) u).symm
  rw [e,e x,spin_toggle,walsh_out (notMem_erase _ _),neg_mul]

variable [Fintype V]

theorem walsh_mean (S : Finset V) : (uniform V).E (walsh S) = if S = ∅ then 1 else 0 := by
  by_cases h : S = ∅
  · subst S
    simp [show walsh (∅ : Finset V) = fun _ => 1 from funext walsh_empty,(uniform V).const]
  obtain ⟨i,u⟩ := nonempty_iff_ne_empty.mpr h
  have v := mean_toggle i (walsh S)
  have e (x : Finset V) : walsh S (toggle i x) = -1 * walsh S x := by
    rw [walsh_in u,neg_one_mul]
  simp only [e,(uniform V).left] at v
  rw [if_neg h]
  linarith

theorem walsh_orthogonal (S T : Finset V) :
    (uniform V).E (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  have e : flips S T = ∅ ↔ S = T := by
    simp only [flips,union_eq_empty,sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Subset.antisymm h.2 h.1,fun h => h ▸ ⟨Subset.rfl,Subset.rfl⟩⟩
  simp only [walsh_mul,walsh_mean,e]

#print axioms walsh_mul
#print axioms walsh_orthogonal
end Bounds86
