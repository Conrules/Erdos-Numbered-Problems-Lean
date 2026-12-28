import ErdosGraph3.CubeWindowMany
import ErdosGraph3.CubePairPredict

/-!
# Predicting the complete parallel pair from three intervals

For i < j the readout may use the counts before i, strictly between
i and j, and after j. We express this by invariance under swaps in
each interval, within I only. In particular the exterior of I is
unrestricted. True predicts that the i-pair is complete. An error
is counted only on squares with exactly one complete pair.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] {I J K : Finset V}
  {i j : V} {f : Rules V} {p : Finset V → Prop}

def Segments (I : Finset V) (i j : V) (p : Finset V → Prop) :=
  ∀ a ∈ I, ∀ b ∈ I, SameSide i a b → SameSide j a b →
    ∀ x : Finset V, a ∉ x → b ∉ x → (p (insert a x) ↔ p (insert b x))

theorem Segments.observe (s : Segments I i j p) (u : J ⊆ I) (v : K ⊆ I)
    (d : Apart J K) (a : i ∈ J) (b : j ∈ K) :
    Observed J i p ∧ Observed K j p := by
  have l (x : V) (hx : x ∈ J) (y : V) (hy : y ∈ J) :=
    s x (u hx) y (u hy)
  have r (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) :=
    s x (v hx) y (v hy) (.inr ⟨d _ a _ hx,d _ a _ hy⟩)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx y hy
    obtain ⟨e,t⟩ := mem_pre.mp hx
    obtain ⟨g,w⟩ := mem_pre.mp hy
    exact l x e y g (.inl ⟨t,w⟩) (.inl ⟨d _ e _ b,d _ g _ b⟩)
  · intro x hx y hy
    obtain ⟨e,t⟩ := mem_post.mp hx
    obtain ⟨g,w⟩ := mem_post.mp hy
    exact l x e y g (.inr ⟨t,w⟩) (.inl ⟨d _ e _ b,d _ g _ b⟩)
  · intro x hx y hy
    obtain ⟨e,t⟩ := mem_pre.mp hx
    obtain ⟨g,w⟩ := mem_pre.mp hy
    exact r x e y g (.inl ⟨t,w⟩)
  · intro x hx y hy
    obtain ⟨e,t⟩ := mem_post.mp hx
    obtain ⟨g,w⟩ := mem_post.mp hy
    exact r x e y g (.inr ⟨t,w⟩)

variable [Fintype V] {N : ℕ}

def fault (f : Rules V) (i j : V) (p : Finset V → Prop) :=
  (uniform V).E fun x => ind (i ∉ x ∧ j ∉ x ∧ wrong f i j p x)

theorem misses_eq (f : Rules V) (p : Finset V → Prop) (lt : i < j) :
    misses f i j (fun x => ¬p x) + misses f j i p = fault f i j p + sqRate f i j := by
  rw [misses,misses,fault,sqRate,← (uniform V).add,← (uniform V).add]
  apply (uniform V).congr
  intro x
  by_cases a : i ∈ x
  · simp [a,hitAt,full,ind]
  by_cases b : j ∈ x
  · simp [b,hitAt,full,ind]
  have t := prediction_point f i j p x
  by_cases g : p x <;>
    simpa [g,hitAt,a,b,full,lt,twin_iff,twin,both,toggle,ind,and_assoc] using t

def Predict (N : ℕ) (I : Finset V) (f : Rules V) :=
  ∀ i ∈ I, ∀ j ∈ I, i < j → ∃ p, Segments I i j p ∧ fault f i j p ≤ 1 / (N : ℝ)^2

theorem Predict.tests (a : Predict N I f) :
    Tests I f fun i j => 1 / (N : ℝ)^2 + sqRate f i j := by
  intro J u K v d i hi j hj
  have lt := d _ hi _ hj
  obtain ⟨p,s,z⟩ := a i (u hi) j (v hj) lt
  obtain ⟨c,g⟩ := s.observe u v d hi hj
  refine ⟨fun x => ¬p x,neg c,neg g,?_⟩
  simp only [not_not,misses_eq f p lt]
  exact add_le_add z le_rfl

theorem Predict.budget (a : Predict N I f) (u : 0 < N) :
    Budget N I f fun i j => (N : ℝ)^2 * sqRate f i j :=
  a.tests.control.budget u (sqRate_nn f)

end Window

#print axioms Window.Segments.observe
#print axioms Window.misses_eq
#print axioms Window.Predict.budget
end Bounds86
