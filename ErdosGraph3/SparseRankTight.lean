import ErdosGraph3.SparseRankSupport

/-!
# A closure property at the critical density

The two integers a and b encode a density test on a family
with s vertices and m edges. At equality b(m−1)=a(s−r).
If denser small families have been deleted, two tight families
sharing an edge have tight intersection and union.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

def Tight (a b r : ℕ) (A : Finset (Finset V)) :=
  b*#A + a*r = a*order A + b

def Mild (a b r k : ℕ) (U : Finset (Finset V)) :=
  ∀ A ⊆ U, A.Nonempty → order A ≤ k → b*#A+a*r ≤ a*order A+b

def Strict (a b r k : ℕ) (U : Finset (Finset V)) :=
  ∀ A ⊆ U, 2 ≤ #A → order A ≤ k → b*#A+a*r < a*order A+b

structure Atom (a b r k : ℕ) (A : Finset (Finset V)) : Prop where
  many : 2 ≤ #A
  small : order A ≤ k
  tight : Tight a b r A
  minimal : ∀ B ⊆ A, 2 ≤ #B → Tight a b r B → B = A

lemma Tight.nonintegral (p : Tight a b r A) (q : 2 ≤ #A) (d : ¬a ∣ b) :
    3 ≤ #A := by
  by_contra! c
  have t : #A = 2 := by omega
  unfold Tight at p
  rw [t] at p
  apply d
  exact ⟨order A-r,by rw [Nat.mul_sub]; omega⟩

theorem Mild.close (p : Mild a b r k U) (t : Tight a b r A) (u : Tight a b r B)
    (m : A ⊆ U) (n : B ⊆ U) (e : (A ∩ B).Nonempty) (v : order (A ∪ B) ≤ k) :
    Tight a b r (A ∪ B) ∧ Tight a b r (A ∩ B) := by
  have f : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have z := union_subset m n
  have j := p _ z (e.mono f) v
  have l := p _ (f.trans z) e ((order_mono f).trans v)
  have w := Nat.mul_le_mul_left a (submodular A B)
  have g := congrArg (b * ·) (card_union_add_card_inter A B)
  rw [Nat.mul_add,Nat.mul_add] at w g
  unfold Tight at *
  constructor <;> omega

theorem Atom.inter (p : Mild a b r (3*k) U) (s : Atom a b r k A)
    (m : A ⊆ U) (n : B ⊆ U) (u : Tight a b r B) (w : order B ≤ 2*k)
    (l : 2 ≤ #(A ∩ B)) : A ⊆ B := by
  have v := (order_union A B).trans (show order A + order B ≤ 3*k by
    have := s.small; omega)
  have h := p.close s.tight u m n (card_pos.mp (by omega)) v
  have e := s.minimal _ inter_subset_left l h.2
  exact inter_eq_left.mp e

theorem Atom.distinct (p : Mild a b r (3*k) U) (s : Atom a b r k A)
    (t : Atom a b r k B) (m : A ⊆ U) (n : B ⊆ U) (ne : A ≠ B) :
    #(A ∩ B) ≤ 1 := by
  by_contra! l
  have e := s.inter p m n t.tight (t.small.trans (by omega)) l
  exact ne (t.minimal A e s.many s.tight)

#print axioms Tight.nonintegral
#print axioms Mild.close
#print axioms Atom.inter
#print axioms Atom.distinct
end Bounds766.Rank
