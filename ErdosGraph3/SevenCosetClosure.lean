import ErdosGraph3.SevenCosetPrime

/-!
# A rectangle completion law for a kernel of size three

Three distinct common neighbours of two columns have first
coordinates in arithmetic progression in every ordering. A fourth
column meeting two of those rows meets all three at the level
of the incidence relation. In the simple graph, one only needs
to exclude a loop at the third row.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def Closed (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c x y z⦄, Apart a b c → x ≠ y → c ≠ z →
    G.Adj a x → G.Adj b x → G.Adj c x →
    G.Adj a y → G.Adj b y → G.Adj c y →
    G.Adj a z → G.Adj b z → G.Adj c z

variable {F R : Type*} [Field F] [AddCommGroup R] (f : F →+ R)
  {x y a b c d u v w z : F × R}

lemma opposite [Fintype F] (two : (2:F) ≠ 0) (h : Nat.card f.ker = 3)
    {p q : F} (hp : p ∈ f.ker) (hq : q ∈ f.ker)
    (p0 : p ≠ 0) (q0 : q ≠ 0) (ne : p ≠ q) : p = -q := by
  by_contra bad
  have e : q ≠ -q := by
    intro e
    exact (mul_ne_zero two q0) (by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp e)
  let S := f.ker.carrier.toFinset
  have v : 3 < #S := three_lt_card_iff.mpr ⟨p,q,-q,0,Set.mem_toFinset.mpr hp,
    Set.mem_toFinset.mpr hq,Set.mem_toFinset.mpr (f.ker.neg_mem hq),
    Set.mem_toFinset.mpr (f.ker.zero_mem),ne,bad,p0,e,q0,neg_ne_zero.mpr q0⟩
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at v
  exact v.ne h.symm

lemma row_relation [Fintype F] (two : (2:F) ≠ 0) (h : Nat.card f.ker = 3)
    (t : Apart a b c) (xy : x ≠ y)
    (ax : On f a x) (bx : On f b x) (cx : On f c x)
    (ay' : On f a y) (by' : On f b y) (cy : On f c y) :
    a.1-b.1 = c.1-a.1 := by
  have e := diff_column f xy (flip f ax) (flip f ay')
  have g := sub_ne_zero.mpr e
  have p := difference f ax bx ay' by'
  have q := difference f ax cx ay' cy
  have l := opposite f two h p q
    (mul_ne_zero (sub_ne_zero.mpr (diff_column f t.1 ax bx)) g)
    (mul_ne_zero (sub_ne_zero.mpr (diff_column f t.2.1 ax cx)) g)
    (fun r => diff_column f t.2.2 bx cx (sub_right_inj.mp (mul_right_cancel₀ g r)))
  rw [← neg_mul,neg_sub] at l
  exact mul_right_cancel₀ g l

theorem polar_closed [Fintype F] (two : (2:F) ≠ 0) (h : Nat.card f.ker = 3) :
    Closed (polar f) := by
  intro a b c x y z t xy cz ax bx cx ay' by' cy az bz
  have r := row_relation f two h t xy ax.2 bx.2 cx.2 ay'.2 by'.2 cy.2
  have e := system_pair f cx.2 ax.2
  rw [← r,system_pair f ax.2 bx.2] at e
  have p := system_pair f az.2 bz.2
  rw [r,sub_mul,map_sub,az.2, e] at p
  exact ⟨cz,sub_left_inj.mp (p.trans (by abel : c.2-a.2 = c.2+z.2-(a.2+z.2)))⟩

#print axioms opposite
#print axioms row_relation
#print axioms polar_closed
end Bounds766.CosetGraph
