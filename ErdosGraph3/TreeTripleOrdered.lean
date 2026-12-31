import ErdosGraph3.TreeTripleNode

/-!
# An arbitrary function of the two adjacent differences

For ordered binary strings x < y < z the colour may be any
function of (δ(x,y),δ(y,z)). No symmetry, tournament condition,
or restriction to pointwise mergers is imposed.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

namespace Cube
variable {n h k : ℕ}

variable {x y w q : Word n} {i j : Fin n} {b : Bool} {c : Finset (Word n) → Bool}

variable {g : ℕ → ℕ → Bool}

def OrderedRule (c : Finset (Word n) → Bool) (g : ℕ → ℕ → Bool) : Prop :=
  ∀ x y u, Before x y → Before y u → c {x,y,u} = g (level x y) (level y u)

def test (g : ℕ → ℕ → Bool) (b : Bool) (i j : ℕ) : Bool :=
  if b then g i j else g j i

lemma across (a : x ∈ child w i false) (b : y ∈ child w i true) : Before x y := by
  obtain ⟨l,p⟩ := mem_child.mp a
  obtain ⟨r,q⟩ := mem_child.mp b
  exact ⟨i,fun j h => (l j h).trans (r j h).symm,p,q⟩

lemma OrderedRule.crossing (h : OrderedRule c g) (l : Before x y)
    (a : x ∈ child w i b) (d : y ∈ child w i b) (v : q ∈ child w i (!b)) :
    c {x,y,q} = test g b i.val (level x y) := by
  cases b
  · have t : level y q = i.val := congrArg Prod.fst (label d v)
    rw [h x y q l (across d v),t]
    rfl
  have t : level q x = i.val := congrArg Prod.fst (label (b := false) v a)
  rw [pair_comm y q,insert_comm x q,h q x y (across v a) l,t]
  rfl

theorem OrderedRule.local_rule (h : OrderedRule c g) : LocalRule c := by
  intro w i b
  refine ⟨fun j => test g b i.val j.1,?_⟩
  intro x a y d u q v
  rcases compare u with p|p
  · exact h.crossing p a d v
  change _ = test g b i.val (level x y)
  rw [insert_comm x y,commute x y]
  exact h.crossing p d a v

theorem OrderedRule.product (h : OrderedRule c g) (p : 0 < n) :
    2*(n+1) ≤ cap c false univ * cap c true univ := h.local_rule.product p

theorem OrderedRule.witness (h : OrderedRule c g) (p : 0 < n) (l : (k-1)^2 < 2*(n+1)) :
    ∃ X : Finset (Word n), #X = k ∧ ∃ z, MonoOn 3 c X z := h.local_rule.witness p l
end Cube

#print axioms Cube.OrderedRule.local_rule
#print axioms Cube.OrderedRule.product
#print axioms Cube.OrderedRule.witness
end Bounds564
