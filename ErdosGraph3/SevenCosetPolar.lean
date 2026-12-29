import ErdosGraph3.SevenDoubleSupply
import ErdosGraph3.SevenRowsTransfer

/-!
# A polarity graph with additive quotient coordinates

Fix a homomorphism f from the additive group of a field F.
Use pairs (i,a) and the symmetric relation f(ij)=a+b. In each
column there is one possible neighbour. Given two rows and
one solution, translation injects all common neighbours into
ker f. The construction is used with kernels of order 2 and 3.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F R : Type*} [Field F] [AddCommGroup R] (f : F →+ R)
  {x y a b c d u v w : F × R}

def On (a b : F × R) : Prop := f (a.1*b.1) = a.2+b.2

def polar : SimpleGraph (F × R) where
  Adj x y := x ≠ y ∧ On f x y
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by unfold On; rw [mul_comm,add_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma flip (p : On f a b) : On f b a := by
  unfold On
  rw [mul_comm,add_comm]
  exact p

lemma unique (u : On f a x) (v : On f a y) (e : x.1 = y.1) : x = y := by
  unfold On at u v
  rw [e] at u
  exact Prod.ext e (add_left_cancel (u.symm.trans v))

lemma diff_column (ab : a ≠ b) (p : On f a x) (q : On f b x) : a.1 ≠ b.1 :=
  fun t => ab (unique f (flip f p) (flip f q) t)

lemma system_pair (p : On f a x) (q : On f b x) :
    f ((a.1-b.1)*x.1) = a.2-b.2 := by
  unfold On at p q
  rw [sub_mul,map_sub,p,q]
  abel

lemma difference (p : On f a x) (q : On f b x) (r : On f a y) (s : On f b y) :
    (a.1-b.1)*(x.1-y.1) ∈ f.ker := by
  rw [AddMonoidHom.mem_ker,mul_sub,map_sub,system_pair f p q,system_pair f r s,sub_self]

variable [Fintype F] [Fintype R]

theorem polar_cap : PairCap (polar f) (Nat.card f.ker) := by
  rw [Nat.card_eq_fintype_card]
  intro a b ne
  let S := joint (polar f) a b
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · change #S ≤ _
    simp [e]
  obtain ⟨p,q⟩ := mem_joint.mp hx
  have cond (y : S) := mem_joint.mp y.property
  let g : S → f.ker := fun y =>
    ⟨_,difference f p.2 q.2 (cond y).1.2 (cond y).2.2⟩
  have inj : Function.Injective g := by
    intro y z eq
    have t : (a.1-b.1)*(x.1-y.val.1) = (a.1-b.1)*(x.1-z.val.1) := congrArg Subtype.val eq
    have l := mul_left_cancel₀ (sub_ne_zero.mpr (diff_column f ne p.2 q.2)) t
    exact Subtype.ext (unique f (cond y).1.2 (cond z).1.2 (sub_right_inj.mp l))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

def reach (a : F × R) (j : F) : F × R := (j,f (a.1*j)-a.2)

omit [Fintype F] [Fintype R] in
lemma potential (a : F × R) (j : F) : On f a (reach f a j) := by
  simp [On,reach,add_sub_cancel]

omit [Fintype F] [Fintype R] in
lemma reach_inj (a : F × R) : Function.Injective (reach f a) :=
  fun _ _ h => congrArg (fun v : F × R => v.1) h

theorem polar_size : (Fintype.card F * Fintype.card R)*(Fintype.card F - 1) ≤
    2*(polar f).edgeSet.ncard := by
  have h := supply_one (G := polar f) (reach f) (reach_inj f)
    (fun a j => or_iff_not_imp_right.mpr fun t => ⟨Ne.symm t,potential f a j⟩)
  rwa [Fintype.card_prod] at h

#print axioms difference
#print axioms polar_cap
#print axioms polar_size
end Bounds766.CosetGraph
