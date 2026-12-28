import ErdosGraph3.CubeStreamFault

/-!
# Aggregate error for three-interval predictions on adaptive faces

A predictor may fail arbitrarily often on some pairs. The only
error considered here is the sum of lower-corner failure rates.
No upper bound on the error of any particular face is needed.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}
  {i j : V} {x y : Finset V} {N : ℕ}

open Window

variable {P : Forecast V} {C : Type*} {c : Finset V → V → C}

def LocalTests (I : Finset V) (P : Forecast V) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → Segments I i j (P i j)

def OnParts (I : Finset V) (c : Finset V → V → C) (P : Forecast V) :=
  ∀ x a, LocalTests (part I c a x) (preview (part I c a x) P x)

variable [Fintype V]

theorem LocalTests.control (h : LocalTests I P) (f : Rules V) :
    Control I f (fun i j => (uniform V).E (expense f P i j)) := by
  apply Tests.control
  intro J u K v d i hi j hj
  have lt := d _ hi _ hj
  obtain ⟨s,t⟩ := (h i (u hi) j (v hj) lt).observe u v d hi hj
  refine ⟨fun x => ¬P i j x,neg s,neg t,?_⟩
  simp only [not_not,misses_eq f (P i j) lt,expense_eq f P lt,le_refl]

theorem OnParts.controls (a : OnParts I c P) (hp : 0 < N) (b : Blind I f) :
    Controls N (depthLimit N) I c f (invoice N f P) := by
  intro x k
  have t : part I c k x ⊆ I := filter_subset _ _
  have q := budget_exact ((a x k).control (pin (part I c k x) f x)) hp
    (fun i j => (uniform V).nnE (expense_nn _ _ i j))
  apply Budget.bounded _ hp (b.pin t x)
  intro J u h
  apply q J u
  intro i hi j hj ne
  have v := h i hi j hj ne
  rw [face_charge (u hi) (u hj),face_charge (u hj) (u hi)] at v
  exact v

theorem OnParts.many (a : OnParts I c P) (p : Partition I c) (b : Blind I f)
    {r : ℝ} (hr : 0 < r) (m : colors I c ≤ r) (hp : 0 < N)
    (l : 2 * (depthLimit N : ℝ) * (N * r) ≤ I.card)
    (t : 12 * (I.card : ℝ) ≤ N * (∑ i ∈ I, bias f i)) :
    (I.card : ℝ)^2 ≤ 2 * (N : ℝ)^4 * depthLimit N * r *
      (bill (mistake f P) I + pairs (sqRate f) I) := by
  have d := (a.controls hp b).many p (invoice_nn _ _ _) hr m hp l t
  rw [billed] at d
  exact d.trans_eq (by ring)

end Stream

#print axioms Stream.LocalTests.control
#print axioms Stream.OnParts.controls
#print axioms Stream.OnParts.many
end Bounds86
