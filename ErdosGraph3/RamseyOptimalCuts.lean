import ErdosGraph3.RamseyOptimalView

/-!
# Numeric tests for deletions that keep both sides

Distribute h deletions among the initial singletons and the
two sides of the core. Keep the sides in their original size
order. The last bit requests the optional loss of grade one.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

def Tag.cherry (s : Tag) := decide (s.l = 0 ∧ s.p = 2)

def Tag.raised (s : Tag) (i j : ℕ) : Tag := ⟨i,j,s.total,s.grade⟩

def Tag.prune (s : Tag) (i j k : ℕ) (b : Bool) : Tag :=
  ⟨s.l-i,s.p-j,s.q-k,if b then 0 else min s.b (cap (s.q-k))⟩

def Legal (s : Tag) (i j k : ℕ) (b : Bool) : Prop :=
  i ≤ s.l ∧ j+2 ≤ s.p ∧ s.p-j ≤ s.q-k ∧ (b = true → s.b = 1 ∧ 0 < k)

instance (s : Tag) (i j k : ℕ) (b : Bool) : Decidable (Legal s i j k b) := by
  unfold Legal
  infer_instance

def Find (s : Tag) (h : ℕ) (P : Tag → Bool) : Bool :=
  (List.range (h+1)).any fun i =>
    (List.range (h-i+1)).any fun j =>
      let k := h-i-j
      (decide (Legal s i j k false) && P (s.prune i j k false)) ||
      (decide (Legal s i j k true) && P (s.prune i j k true))

lemma found {P : Tag → Bool} : Find s h P = true ↔
    ∃ i j k b, i+j+k = h ∧ Legal s i j k b ∧ P (s.prune i j k b) = true := by
  unfold Find
  simp only [List.any_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i,l,j,y,g⟩
    rcases g with w|w
    · exact ⟨i,j,h-i-j,false,by omega,w⟩
    exact ⟨i,j,h-i-j,true,by omega,w⟩
  rintro ⟨i,j,k,b,t,g⟩
  refine ⟨i,by omega,j,by omega,?_⟩
  rw [show h-i-j = k by omega]
  cases b
  · exact .inl g
  exact .inr g

lemma Legal.total {b : Bool} (v : Legal s i j k b) :
    (s.prune i j k b).total + (i+j+k) = s.total := by
  obtain ⟨l,p,q,_⟩ := v
  simp only [Tag.total,Tag.prune]
  omega

#print axioms found
#print axioms Legal.total
end Bounds562.Step.Optimal
