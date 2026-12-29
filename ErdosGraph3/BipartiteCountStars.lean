import ErdosGraph3.WengerRange

/-!
# Bounding stars inside a bipartition

Count pairs consisting of a vertex in B and an r-subset of
its neighbours in A. A bound of d common neighbours turns the
same argument into estimates for any forbidden K(r,d+1).
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c x y z : V}
  {k l n m s d r t : ℕ} {A B S : Finset V}

def Cap (G : SimpleGraph V) (r d : ℕ) :=
  ∀ S : Finset V, #S = r → #(univ.filter fun x => S ⊆ ns G x) ≤ d

lemma cap_two (p : PairCap G d) : Cap G 2 d := by
  intro S h
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
  apply le_trans _ (p ne)
  apply card_le_card
  intro a ha
  have e := (mem_filter.mp ha).2
  exact mem_joint.mpr ⟨(mem_ns.mp (e (by simp))).symm,(mem_ns.mp (e (by simp))).symm⟩

lemma cap_three (p : No33 G) : Cap G 3 2 := by
  intro S h
  obtain ⟨x,y,z,q,u,v,rfl⟩ := card_eq_three.mp h
  apply le_trans _ (p (a := x) (b := y) (c := z) ⟨q,u,v⟩)
  apply card_le_card
  intro a ha
  have e := (mem_filter.mp ha).2
  exact mem_triple.mpr ⟨(mem_ns.mp (e (by simp))).symm,(mem_ns.mp (e (by simp))).symm,
    (mem_ns.mp (e (by simp))).symm⟩

theorem Cap.stars (p : Cap G r d) (w : G.IsBipartiteWith A B) :
    (∑ b ∈ B, (D G b).choose r) ≤ (#A).choose r*d := by
  have h (b : V) (hb : b ∈ B) : (D G b).choose r =
      ∑ S ∈ A.powersetCard r, if S ⊆ ns G b then 1 else 0 := by
    have fit : ns G b ⊆ A := fun _ h => isBipartiteWith_neighborSet_subset w.symm hb (mem_ns.mp h)
    have e : (A.powersetCard r).filter (fun S => S ⊆ ns G b) =
        (ns G b).powersetCard r := by
      ext S
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun u => ⟨u.2,u.1.2⟩,fun u => ⟨⟨u.1.trans fit,u.2⟩,u.1⟩⟩
    rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one,card_powersetCard,D]
  rw [sum_congr rfl h,sum_comm]
  have q : (#A).choose r*d = ∑ _ ∈ A.powersetCard r, d := by
    rw [sum_const,smul_eq_mul,card_powersetCard]
  rw [q]
  apply sum_le_sum
  intro S hS
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (card_le_card (filter_subset_filter _ (subset_univ B))).trans
    (p _ (mem_powersetCard.mp hS).2)

lemma tangent (s d m : ℕ) :
    m.choose (s+1) + d*m.choose s ≤ d.choose (s+1) + m*m.choose s := by
  rcases le_total m d with h|h
  · induction d, h using Nat.le_induction with
    | base => exact le_rfl
    | succ d hd ih =>
      rw [Nat.choose_succ_succ' d s,Nat.succ_mul]
      have a := Nat.choose_le_choose s hd
      omega
  suffices aux : ∀ i, d ≤ i → i ≤ m →
      i.choose (s+1) + d*m.choose s ≤ d.choose (s+1) + i*m.choose s from aux m h le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i hi ih =>
    intro im
    rw [Nat.choose_succ_succ' i s,Nat.succ_mul]
    have a := Nat.choose_le_choose s (Nat.le_of_succ_le im)
    specialize ih (Nat.le_of_succ_le im)
    omega

theorem Cap.tangent_bound (p : Cap G (s+1) d) (w : G.IsBipartiteWith A B) (m : ℕ) :
    #B*m.choose (s+1) + G.edgeSet.ncard*m.choose s ≤
      (#A).choose (s+1)*d + #B*(m*m.choose s) := by
  have h := sum_le_sum (s := B) fun b _ => tangent s (D G b) m
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul,bip_count w.symm,
    sum_const,smul_eq_mul,sum_const,smul_eq_mul] at h
  exact h.trans (Nat.add_le_add_right (p.stars w) _)

#print axioms Cap.stars
#print axioms tangent
#print axioms Cap.tangent_bound
end Bounds766.Count
