import ErdosGraph3.CubePulse

/-!
# Exact edge count of the extremal graph for a fixed tournament

Each pivot contributes a single binomial coefficient of order
n-2 as its surplus above half of its direction. The threshold
chooses one of the two indices nearest the middle with the
required parity.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {n : ℕ} {i j : Fin n}

def events (p : Finset (Fin n) → Prop) := univ.filter p

theorem sum_ind_card (p : Finset (Fin n) → Prop) :
    (∑ x, ind (p x)) = ((events p).card : ℝ) := by
  simp only [events,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem two_erased (ne : j ≠ i) (m : ℕ) :
    (2 : ℝ)^n * (uniform (Fin n)).E
      (fun x => ind (((x.erase i).erase j).card = m)) = 4 * (n-2).choose m := by
  let p (x : Finset (Fin n)) := ((x.erase i).erase j).card = m
  let q (x : Finset (Fin n)) := j ∉ x ∧ p x
  have a : 2 * (uniform _).E (fun x => ind (q x)) = (uniform _).E (fun x => ind (p x)) :=
    half_face j p (fun x => by simp [p,erase_toggle ne])
  have b := half_face i q (fun x => by simp [q,p,toggle_other ne])
  have w : (events (fun x => i ∉ x ∧ q x)) = powersetCard m ((univ.erase i).erase j) := by
    ext x
    simp only [events,mem_filter,mem_univ,true_and,mem_powersetCard,q,p]
    constructor
    · rintro ⟨ni,nj,t⟩
      rw [erase_eq_of_notMem ni,erase_eq_of_notMem nj] at t
      exact ⟨fun _ u => mem_erase.mpr ⟨fun h => nj (h ▸ u),
        mem_erase.mpr ⟨fun h => ni (h ▸ u),mem_univ _⟩⟩,t⟩
    · rintro ⟨u,t⟩
      have ni : i ∉ x := fun e => (mem_erase.mp (mem_erase.mp (u e)).2).1 rfl
      have nj : j ∉ x := fun e => (mem_erase.mp (u e)).1 rfl
      exact ⟨ni,nj,by rwa [erase_eq_of_notMem ni,erase_eq_of_notMem nj]⟩
  have c : (2 : ℝ)^n * (uniform _).E (fun x => ind (i ∉ x ∧ q x)) = (n-2).choose m := by
    rw [scale_mean]
    rw [sum_ind_card,w,card_powersetCard,
      card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,Nat.sub_sub]
  change (2 : ℝ)^n * (uniform _).E (fun x => ind (p x)) = _
  rw [← a,← b,← c]
  ring

namespace Tournament
variable (A : Tournament (Fin n))

def bonus (i : Fin n) := (n-2).choose (A.target i-1)

theorem bias_count (hn : 2 ≤ n) (i : Fin n) :
    (2 : ℝ)^n * bias A.optimal i = 4 * A.bonus i := by
  obtain ⟨j,_,ne⟩ := exists_mem_ne
    (show 1 < (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega) i
  have p : 0 < A.target i := by
    have a := (middle_spec n (A.out i).card).1
    rw [target,Fintype.card_fin]
    omega
  have t (x : Finset (Fin n)) : ((x.erase i).erase j).card + 1 = A.target i ↔
      ((x.erase i).erase j).card = A.target i - 1 := by omega
  rw [A.bias_layer ne]
  simp only [t]
  exact two_erased ne _

theorem count (hn : 2 ≤ n) :
    4 * A.graph.edgeSet.ncard = n * 2^n + 4 * ∑ i, A.bonus i := by
  have e := edge_identity A.sub
  rw [A.rule,mul_add,mul_sum] at e
  simp only [A.bias_count hn,← mul_sum] at e
  have v : (4 : ℝ) * A.graph.edgeSet.ncard =
      (n : ℝ) * 2^n + 4 * ∑ i, (A.bonus i : ℝ) := by linarith
  exact_mod_cast v

theorem extremal (hn : 2 ≤ n) {H : Graph n} (h : H ≤ cube n) (a : A.Respects (edgeRule H)) :
    4 * H.edgeSet.ncard ≤ n * 2^n + 4 * ∑ i, A.bonus i := by
  rw [← A.count hn]
  exact Nat.mul_le_mul_left _ (A.upper h a)

end Tournament

#print axioms two_erased
#print axioms Tournament.count
#print axioms Tournament.extremal
end Bounds86
