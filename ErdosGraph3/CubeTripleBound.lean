import ErdosGraph3.CubeTripleEnd

/-!
# A two-exponential bound for ordered triples with a fixed palette

For q colors let s=(q+2)^(qm+1). An end-stable sequence of
length s reduces the problem to pair Ramsey. We keep one
additional element in the reservoir so that every selected
pair can be evaluated at the same third point.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Triples

def length (q m : ℕ) := (q+2)^(q*m+1)

def limit (q m : ℕ) := base q (length q m) ^ length q m

theorem limit_pos (q m : ℕ) : 0 < limit q m :=
  pow_pos (Nat.succ_pos _) _

theorem one_cost (q r : ℕ) : cost q 1 r = q*r+1 := by
  have u (n : ℕ) : reserve id n = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [reserve,id_eq,ih]
  exact u _

theorem pairs_bound (q m : ℕ) : cost q 2 m ≤ length q m := by
  have h (n : ℕ) : reserve (cost q 1) n ≤ (q+2)^n := by
    induction n with
    | zero => simp [reserve]
    | succ n ih =>
      rw [reserve,one_cost,pow_succ']
      have t : 1 ≤ (q+2)^n := Nat.one_le_pow _ _ (by omega)
      have v := Nat.mul_le_mul_left q ih
      rw [Nat.add_mul]
      omega
  exact h _

variable {V C : Type*} [LinearOrder V] [Fintype C] [Nonempty C]
  {I : Finset V} {m : ℕ}

def Same (f : V → V → V → C) (S : Finset V) (z : C) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → f a b c = z

theorem homogeneous (f : V → V → V → C) (h : limit (Fintype.card C) m ≤ I.card) :
    ∃ S ⊆ I, m ≤ S.card ∧ ∃ z, Same f S z := by
  let s := length (Fintype.card C) m
  obtain ⟨P,hP,w,T,_,e,d,t⟩ := extend f (s := s) h le_rfl
  rw [Nat.sub_self,pow_zero] at e
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card from e)
  let g (A : Finset V) := if u : A.Nonempty then f (A.min' u) (A.max' u) j
    else Classical.arbitrary C
  have a : cost (Fintype.card C) 2 m ≤ P.card := (pairs_bound _ _).trans_eq w.symm
  obtain ⟨S,u,l,z,y⟩ := finite_ramsey 2 m P a g
  refine ⟨S,u.trans hP,l,z,?_⟩
  intro a ha b hb c hc ab bc
  have v := t _ (u ha) _ (u hb) ab c (mem_union_left _ (u hc))
    j (mem_union_right _ hj) bc (d b (u hb) _ hj)
  refine v.trans ?_
  have q := y {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [ab.ne])
  simpa only [g,dif_pos (insert_nonempty _ _),min'_pair,max'_pair,
    min_eq_left ab.le,max_eq_right ab.le] using q

end Triples

#print axioms Triples.pairs_bound
#print axioms Triples.homogeneous
end Bounds86
