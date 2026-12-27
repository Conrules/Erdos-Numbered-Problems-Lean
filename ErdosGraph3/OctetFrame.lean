import ErdosGraph3.OctetMasks

/-!
# A balanced rectangular array with a cut for every row pair

There are eight rows and an arbitrary finite number of columns.
Each column has distinct entries. Each specified symbol in each
specified row occurs in over one ninth of all columns. Hence any
nine choices of row and symbol must have two hits in one column.
The cuts require the two entries at a column to lie on the same
side of the cut for that row pair.
-/

namespace Bounds811.Octet
open Finset
open scoped Classical

structure Frame (V : Type*) [Fintype V] where
  val : I → V → I
  wall : I → I → ℕ
  sym : ∀ i j, wall i j = wall j i
  valid : ∀ i j, i ≠ j → wall i j ∈ cuts
  apart : ∀ i j, i ≠ j → ∀ z, val i z ≠ val j z
  linked : ∀ i j, i ≠ j → ∀ z, side (wall i j) (val i z) = side (wall i j) (val j z)
  mass : ∀ i a, Fintype.card V < 9*#{z | val i z = a}

variable {V : Type*} [Fintype V] (F : Frame V)

def Frame.relabel (p : Perm) : Frame V where
  val i z := p.symm (F.val i z)
  wall i j := rename p (F.wall i j)
  sym i j := congrArg _ (F.sym i j)
  valid i j h := cut_rename p (F.valid _ _ h)
  apart i j h z := p.symm.injective.ne (F.apart _ _ h z)
  linked i j h z := by simp only [side_rename,Equiv.apply_symm_apply,F.linked i j h z]
  mass i a := by
    simp only [Equiv.symm_apply_eq]
    exact F.mass i _

theorem Frame.hit (i a : I) : ∃ z, F.val i z = a := by
  have h := F.mass i a
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #{z | F.val i z = a} by omega)
  exact ⟨z,(mem_filter.mp hz).2⟩

theorem Frame.hit_sum (i : I) (s : ℕ) :
    count (side s) * (Fintype.card V+1) ≤
      9 * (∑ z, (side s (F.val i z)).toNat) := by
  have each (a : I) : (side s a).toNat * (Fintype.card V+1) ≤
      9 * (∑ z, if F.val i z = a then (side s (F.val i z)).toNat else 0) := by
    rw [← sum_filter]
    have eq := sum_congr (s₁ := {z | F.val i z = a}) rfl
      (fun z hz => congrArg (fun x => (side s x).toNat) (mem_filter.mp hz).2)
    rw [eq,sum_const,smul_eq_mul]
    have hh := F.mass i a
    cases side s a <;> simp
    omega
  have hs := sum_le_sum (s := univ) fun a _ => each a
  rw [← sum_mul,← count_eq,← mul_sum,sum_comm] at hs
  simpa using hs

def hits (p q r s : ℕ) (a b c d : I) :=
  (side p a).toNat + (side q b).toNat + (side r c).toNat + (side s d).toNat

theorem Frame.collision (i j k l : I) {p q r s : ℕ}
    (h : 9 ≤ count (side p)+count (side q)+count (side r)+count (side s)) :
    ∃ z, 2 ≤ hits p q r s (F.val i z) (F.val j z) (F.val k z) (F.val l z) := by
  by_contra! bad
  have he := sum_le_sum (s := univ) (fun z _ => Nat.le_of_lt_succ (bad z))
  simp only [hits,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ] at he
  have hh := Nat.mul_le_mul_right (Fintype.card V+1) h
  simp only [add_mul] at hh
  have := F.hit_sum i p
  have := F.hit_sum j q
  have := F.hit_sum k r
  have := F.hit_sum l s
  omega

#print axioms Frame.hit
#print axioms Frame.collision
end Bounds811.Octet
