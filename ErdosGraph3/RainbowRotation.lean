import ErdosGraph3.RainbowWalks

/-!
# Counting coloured four-walks in both directions

Rotating each walk turns the sum of the matrix energies into the
second moment of agreement. Repeated vertices are included here.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {x y : V} {d : ℕ}

private theorem gram_identity {U W : Type*} [Fintype U] [Fintype W] (g : U → W → ℝ) :
    (∑ i, ∑ j, (∑ k, g i k * g j k)^2) = ∑ k, ∑ l, (∑ i, g i k * g i l)^2 := by
  simp only [sq,sum_mul_sum]
  let f := fun p : U × U => fun q : W × W =>
    g p.1 q.1 * g p.2 q.1 * (g p.1 q.2 * g p.2 q.2)
  have h : (∑ p, ∑ q, f p q) = ∑ q, ∑ p, f p q := sum_comm
  simp only [Fintype.sum_prod_type,f] at h
  rw [h]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Balanced.rotate (h : Balanced c d) :
    ∑ x, ∑ y, energy (walks c x y) =
      ∑ x, ∑ y, (agreement c x y:ℝ)^2 := by
  let g := fun p : V × A => fun z => hit c p.1 z p.2
  have e : ∀ z w, ∑ p, g p z*g p w = (agreement c z w:ℝ) := by
    intro z w
    rw [Fintype.sum_prod_type,← walk_trace]
    unfold diagonal walks g
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by
      rw [h.flip x z i,h.flip x w i]
  have a := gram_identity g
  simp_rw [e] at a
  rw [← a]
  simp only [Fintype.sum_prod_type,energy,walks,g]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

omit [Fintype A] in
theorem Balanced.same (h : Balanced c d) (x : V) (i j : A) :
    walks c x x i j = if i = j then (d:ℝ) else 0 := by
  have e : ∀ z, hit c x z i * hit c x z j =
      if i = j then hit c x z i else 0 := by
    intro z
    by_cases a : x ≠ z ∧ c x z = i
    · obtain ⟨ne,rfl⟩ := a; simp [hit,ne]
    · simp [hit,a]
  unfold walks
  by_cases eq : i = j
  · simp only [e,if_pos eq,h.count]
  · simp [e,eq]

theorem Balanced.self_energy (h : Balanced c d) (x : V) :
    energy (walks c x x) = Fintype.card A * (d:ℝ)^2 := by
  simp [energy,h.same,ite_pow]

theorem Balanced.self_agree (h : Balanced c d) (x : V) :
    (agreement c x x:ℝ) = Fintype.card A * (d:ℝ) := by
  rw [← walk_trace]
  simp [diagonal,h.same]

theorem Balanced.total (h : Balanced c d) (x : V) :
    ∑ y, (agreement c x y:ℝ) = Fintype.card A * (d:ℝ)^2 := by
  have e : ∀ i, ∑ y, walks c x y i i = (d:ℝ)^2 := by
    intro i
    unfold walks
    rw [sum_comm]
    simp_rw [← mul_sum]
    have z : ∀ v, ∑ y, hit c y v i = (d:ℝ) := by
      intro v
      exact (sum_congr rfl fun y _ => h.flip y v i).trans (h.count v i)
    simp_rw [z]
    rw [← sum_mul,h.count,sq]
  simp_rw [← walk_trace,diagonal]
  rw [sum_comm]
  simp [e]

omit [Fintype A] in
theorem walks_nonneg (c : V → V → A) (x y : V) (i j : A) :
    0 ≤ walks c x y i j := by
  apply sum_nonneg
  intro z _
  unfold hit
  split_ifs <;> norm_num

theorem completion_bound (c : V → V → A) (ne : x ≠ y) :
    energy (complete c x y) ≤ energy (walks c x y) +
      2*(agreement c x y:ℝ)+1 := by
  rw [complete_energy c ne,← walk_trace]
  have a : walks c x y (c x y) (c x y) ≤ diagonal (walks c x y) :=
    single_le_sum (f := fun i => walks c x y i i) (fun i _ => walks_nonneg _ _ _ _ _)
      (mem_univ (c x y))
  linarith only [a]

#print axioms Balanced.rotate
end Bounds811
