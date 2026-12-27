import ErdosGraph3.CubeOrbit
import Mathlib.Data.ZMod.Basic

/-!
# Detecting a square from two separated blocks

The pivot of an ordered block can be obstructed if both of its sides
contain a pair of present edges on some rearrangement of the block.
For a fixed base word at most one of any collection of disjoint,
ordered blocks can be obstructed. The witnesses in the two blocks
do not have to be the same word.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}

abbrev Rules (V : Type*) := V → Finset V → ZMod 2

def Blind (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, ∀ x, f i (insert i x) = f i x

def SquareFree (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x : Finset V, i ∉ x → j ∉ x →
    f i x = 1 → f i (insert j x) = 1 → f j x = 1 → f j (insert i x) = 1 → False

def SameSide (i a b : V) := (a < i ∧ b < i) ∨ (i < a ∧ i < b)

def SideSymmetric (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, ∀ a ∈ I, ∀ b ∈ I, SameSide i a b →
    ∀ x : Finset V, a ∉ x → b ∉ x → f i (insert a x) = f i (insert b x)

structure Block (I : Finset V) where
  p : V
  lo : Finset V
  hi : Finset V
  pin : p ∈ I
  low : ∀ a ∈ lo, a ∈ I ∧ a < p
  high : ∀ a ∈ hi, a ∈ I ∧ p < a

namespace Block
variable (A : Block I)

def axes := A.lo ∪ A.hi

def support := insert A.p A.axes

theorem disj : Disjoint A.lo A.hi :=
  disjoint_left.mpr fun a ha hb => (A.low a ha).2.asymm (A.high a hb).2

theorem axis {a : V} (ha : a ∈ A.axes) : a ∈ I ∧ a ≠ A.p := by
  rcases mem_union.mp ha with h|h
  · exact ⟨(A.low _ h).1,(A.low _ h).2.ne⟩
  · exact ⟨(A.high _ h).1,(A.high _ h).2.ne'⟩

theorem off : A.p ∉ A.axes := fun h => (A.axis h).2 rfl

theorem center : A.p ∈ A.support := mem_insert_self _ _

theorem covers {a : V} (ha : a ∈ A.axes) : a ∈ A.support :=
  mem_insert_of_mem ha

def Hit (f : Rules V) (L x : Finset V) :=
  ∃ y, Orbit A.axes x y ∧ ∃ a ∈ L, a ∉ y ∧ f A.p y = 1 ∧ f A.p (insert a y) = 1

def Bad (f : Rules V) (x : Finset V) :=
  A.p ∉ x ∧ A.Hit f A.lo x ∧ A.Hit f A.hi x

theorem hit_orbit {f : Rules V} {x y L : Finset V} (h : Orbit A.axes x y) :
    A.Hit f L x ↔ A.Hit f L y :=
  ⟨fun ⟨z,hz,p⟩ => ⟨z,h.symm.trans hz,p⟩, fun ⟨z,hz,p⟩ => ⟨z,h.trans hz,p⟩⟩

end Block

variable {f : Rules V}

theorem stable_pair (h : SideSymmetric I f) (A : Block I) {i j : V}
    (hi : i ∈ I) (hj : j ∉ A.axes)
    (hside : ∀ a ∈ A.axes, ∀ b ∈ A.axes, SameSide i a b)
    {x y : Finset V} (g : Orbit A.axes x y)
    (u : f i x = 1) (v : f i (insert j x) = 1) :
    f i y = 1 ∧ f i (insert j y) = 1 := by
  apply (g (fun z => f i z = 1 ∧ f i (insert j z) = 1) _).mp ⟨u,v⟩
  intro a ha b hb w na nb
  have t := h i hi a (A.axis ha).1 b (A.axis hb).1 (hside a ha b hb)
  have aj : a ≠ j := by rintro rfl; contradiction
  have bj : b ≠ j := by rintro rfl; contradiction
  have r := t (insert j w) (by simp [aj,na]) (by simp [bj,nb])
  rw [insert_comm a j,insert_comm b j] at r
  dsimp
  rw [t w na nb,r]

theorem separated (h : SideSymmetric I f) (q : SquareFree I f)
    (A B : Block I) (sep : ∀ a ∈ A.support, ∀ b ∈ B.support, a < b)
    (x : Finset V) (u : A.Bad f x) (v : B.Bad f x) : False := by
  have lt := sep _ A.center _ B.center
  have l : ∀ a ∈ A.axes, a < B.p := fun a ha => sep a (A.covers ha) _ B.center
  have r : ∀ b ∈ B.axes, A.p < b := fun b hb => sep _ A.center b (B.covers hb)
  have na : A.p ∉ B.axes := fun ha => (r _ ha).false
  have nb : B.p ∉ A.axes := fun hb => (l _ hb).false
  have d : Disjoint A.axes B.axes := disjoint_left.mpr fun a ha hb =>
    (sep a (A.covers ha) a (B.covers hb)).false
  obtain ⟨y,gy,a,ha,ay,fy,fa⟩ := u.2.2
  obtain ⟨z,gz,b,hb,bz,fz,fb⟩ := v.2.1
  have by' := mt (gy.outside nb).mpr v.1
  have az := mt (gz.outside na).mpr u.1
  have e := h _ A.pin a (A.high _ ha).1 _ B.pin (.inr ⟨(A.high _ ha).2,lt⟩) y ay by'
  have t := h _ B.pin b (B.low _ hb).1 _ A.pin (.inl ⟨(B.low _ hb).2,lt⟩) z bz az
  obtain ⟨w,wy,wz⟩ := Orbit.commute d gy gz
  obtain ⟨s₁,s₂⟩ := stable_pair h B A.pin B.off
    (fun c hc e he => .inr ⟨r c hc,r e he⟩) wy fy (e.symm.trans fa)
  obtain ⟨s₃,s₄⟩ := stable_pair h A B.pin A.off
    (fun c hc e he => .inl ⟨l c hc,l e he⟩) wz fz (t.symm.trans fb)
  exact q _ A.pin _ B.pin lt w (mt (wz.outside A.off).mpr az)
    (mt (wy.outside B.off).mpr by') s₁ s₂ s₃ s₄

#print axioms separated
end Bounds86
