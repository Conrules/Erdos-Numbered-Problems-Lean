import ErdosGraph3.PairStarImage

/-!
# Extending a list by unit kernels

Embed the actual leaf indices into the slots of the block.
Every unused kernel is one, so the value of the product and
the lower gate on individual means are unchanged.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I]

def addLeaves (S : I → Law X) (e : I ↪ idx m) (σ : Law X) : Laws X m :=
  pack m (Function.extend e S (fun _ => σ))

def pad (F : I → X → V → ℝ) (e : I ↪ idx m) :=
  Function.extend e F (fun _ _ _ => (1:ℝ))

def kernel (F : I → X → V → ℝ) (x : I → X) (w : V) :=
  ∏ i, F i (x i) w

def large (μ : Law V) (F : I → X → V → ℝ) (b : ℝ) (x : I → X) :=
  ∀ i, 1-b ≤ z μ (F i) (x i)

omit [Fintype I] [DecidableEq I] in
lemma add_same (S : I → Law X) (e : I ↪ idx m) (σ : Law X) :
    (fun i => entry m (addLeaves S e σ) (e i)) = S := by
  funext i
  rw [addLeaves,unpack,e.injective.extend_apply]

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] in
lemma pad_same (F : I → X → V → ℝ) (e : I ↪ idx m) (i : I) :
    pad F e (e i) = F i := e.injective.extend_apply _ _ _

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] in
lemma pad_extra (F : I → X → V → ℝ) (e : I ↪ idx m) {j : idx m} (h : j ∉ Set.range e) :
    pad F e j = fun _ _ => 1 := Function.extend_apply' _ _ _ h

lemma unit_test (μ : Law V) (σ : Law X) (h : 0 ≤ δ) (H : ℝ) :
    Rectangle μ σ (fun _ _ => 1) (1+δ) (exp (-H)) := by
  apply Test.rectangle
  intro f g B l u v
  have i := mean_nonneg σ (fun x => (u x).1)
  have j := mean_nonneg μ (fun w => (v w).1)
  simp only [val,one_mul,right]
  linarith only [mul_nonneg (mul_nonneg h i) j,mul_nonneg (exp_pos (-H)).le l]

omit [Fintype I] [DecidableEq I] in
lemma padded (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ) (e : I ↪ idx m)
    (σ : Law X) (h : 0 ≤ L) (l : 0 ≤ δ)
    (u : ∀ i x v, 0 ≤ F i x v ∧ F i x v ≤ exp L)
    (w : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H))) :
    Leaves μ m (addLeaves S e σ) (pad F e) L H δ := by
  constructor
  · intro j
    by_cases a : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := a
      rw [pad_same]
      exact u k
    rw [pad_extra _ _ a]
    exact fun _ _ => ⟨zero_le_one,one_le_exp h⟩
  intro j
  by_cases a : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := a
    rw [pad_same,addLeaves,unpack,e.injective.extend_apply]
    exact w k
  rw [pad_extra _ _ a]
  exact unit_test _ _ l _

omit [DecidableEq I] [Fintype X] [Fintype V] in
lemma star_pad (F : I → X → V → ℝ) (e : I ↪ idx m) (x : Block X m) :
    star m (pad F e) x = kernel F (view e x) := by
  funext w
  exact (Fintype.prod_of_injective e e.injective _ _
    (fun j h => by rw [pad_extra F e h]) (fun i => by rw [pad_same]; rfl)).symm

omit [Fintype I] [DecidableEq I] [Fintype X] in
lemma large_pad (μ : Law V) (F : I → X → V → ℝ) (e : I ↪ idx m) (x : Block X m)
    (h : 0 ≤ b) : allLarge μ m (pad F e) b x ↔ large μ F b (view e x) := by
  constructor
  · intro g i
    have u := g (e i)
    rw [pad_same] at u
    exact u
  intro g j
  by_cases u : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := u
    rw [pad_same]
    exact g i
  rw [pad_extra F e u,z,mean_const]
  linarith only [h]

#print axioms padded
#print axioms star_pad
#print axioms large_pad
end Bounds562.Star
