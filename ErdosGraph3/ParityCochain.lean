import ErdosGraph3.TriangleBounds
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# A mod-two obstruction to colouring

We work directly on lists. The coboundary is the sum over all
single deletions, including the deletion from a singleton to
the empty list. No topological results are assumed.
-/

namespace Bounds1013.Parity

abbrev Bit := ZMod 2
abbrev Co (X : Type) := List X → Bit

variable {X Y : Type}

@[simp] theorem twice (a : Bit) : a+a = 0 := CharTwo.add_self_eq_zero a
@[simp] theorem cancel (a b : Bit) : a+(a+b) = b := CharTwo.add_cancel_left a b
@[simp] theorem cancel' (a b : Bit) : a+b+b = a := CharTwo.add_cancel_right a b

def D (f : Co X) : Co X
  | [] => 0
  | x :: l => f l + D (fun t => f (x::t)) l

@[simp] theorem D_nil (f : Co X) : D f [] = 0 := rfl

theorem D_cons (f : Co X) (x : X) (l : List X) :
    D f (x::l) = f l + D (fun t => f (x::t)) l := rfl

theorem D_add (f g : Co X) (l : List X) :
    D (fun t => f t + g t) l = D f l + D g l := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [D_cons, D_cons f, D_cons g, ih (fun t => f (x::t)) (fun t => g (x::t))]
    ac_rfl

theorem D_map (u : X → Y) (f : Co Y) (l : List X) :
    D (fun t => f (t.map u)) l = D f (l.map u) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [D_cons,List.map_cons,D_cons f]
    exact congrArg (f (l.map u) + ·) (ih (fun t => f (u x::t)))

@[simp] theorem D_zero (l : List X) : D (fun _ => 0) l = 0 := by
  induction l <;> simp [D, *]

@[simp] theorem D_twice (f : Co X) (l : List X) : D (D f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [D_cons]
    have h : (fun t => D f (x::t)) = (fun t => f t + D (fun w => f (x::w)) t) := rfl
    rw [h,D_add,ih,add_zero,twice]

theorem D_congr {f g : Co X} {l : List X}
    (h : ∀ t, t ⊆ l → t.length+1 = l.length → f t = g t) : D f l = D g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [D_cons,D_cons, h l (List.subset_cons_of_subset x (List.Subset.refl _)) rfl]
    apply congrArg
    apply ih
    intro t ht hn
    exact h (x::t) (List.cons_subset_cons x ht) (by simp [hn])

theorem D_vanish {f : Co X} {l : List X}
    (h : ∀ t, t ⊆ l → t.length+1 = l.length → f t = 0) : D f l = 0 :=
  (D_congr (g := fun _ => 0) h).trans (D_zero _)

abbrev Signed (V : Type) := Bool × V
abbrev Word (V : Type) := List (Signed V)
variable {V : Type}

def opp (x : Signed V) : Signed V := (!x.1,x.2)
def turn (l : Word V) : Word V := l.map opp

@[simp] theorem opp_opp (x : Signed V) : opp (opp x) = x := by simp [opp]
@[simp] theorem turn_nil : turn ([] : Word V) = [] := rfl
@[simp] theorem turn_turn (l : Word V) : turn (turn l) = l := by
  simp [turn, List.map_map, Function.comp_def]
@[simp] theorem turn_len (l : Word V) : (turn l).length = l.length := by simp [turn]

/-- The identity of an augmented equivariant cochain on the indicated lists. -/
def Coherent (P : Word V → Prop) (f : Co (Signed V)) : Prop :=
  ∀ l, P l → D f l = f l + f (turn l)

def Height (P : Word V → Prop) (n : ℕ) : Prop :=
  ∀ f, Coherent P f → (∀ l, P l → n ≤ l.length → f l = 0) → f [] = 0

#print axioms D_twice
#print axioms D_congr
end Bounds1013.Parity
