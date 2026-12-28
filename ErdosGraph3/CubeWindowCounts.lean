import ErdosGraph3.CubeWindowGraph

/-!
# An explicit size bound for three exact Hamming counts

Here the readout is an arbitrary table of three natural numbers,
different for each pair of directions. No parities or low degree
assumptions are needed. The result also allows prediction errors
on a fraction at most 4/N² of the squares of each pair.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window
variable {V : Type*} [LinearOrder V] {N : ℕ} {i j a b : V}

def count (B x : Finset V) := (B ∩ x).card

theorem count_swap (B : Finset V) (w : a ∈ B ↔ b ∈ B)
    {x : Finset V} (u : a ∉ x) (v : b ∉ x) :
    count B (insert a x) = count B (insert b x) := by
  by_cases t : a ∈ B
  · have e : B ∩ insert a x = insert a (B ∩ x) := by ext; simp [t]
    have g : B ∩ insert b x = insert b (B ∩ x) := by ext; simp [w.mp t]
    rw [count,count,e,g,card_insert_of_notMem (by simp [u]),card_insert_of_notMem (by simp [v])]
  · have e : B ∩ insert a x = B ∩ x := by ext; simp; grind
    have g : B ∩ insert b x = B ∩ x := by ext; simp; grind
    rw [count,count,e,g]

variable [Fintype V]

def three (i j : V) (g : ℕ → ℕ → ℕ → Prop) (x : Finset V) :=
  g (count (pre univ i) x) (count (post univ i ∩ pre univ j) x) (count (post univ j) x)

theorem three_segments (i j : V) (g : ℕ → ℕ → ℕ → Prop) :
    Segments univ i j (three i j g) := by
  intro a _ b _ h t x u v
  have l : a < i ↔ b < i := by rcases h with p|p <;> grind
  have r : j < a ↔ j < b := by rcases t with p|p <;> grind
  have k : i < a ↔ i < b := by rcases h with p|p <;> grind
  have m : a < j ↔ b < j := by rcases t with p|p <;> grind
  rw [three,three,count_swap (pre univ i) (by simp [l]) u v,
    count_swap (post univ i ∩ pre univ j) (by simp [k,m]) u v,
    count_swap (post univ j) (by simp [r]) u v]

def ThreeCounts (N : ℕ) (f : Rules V) :=
  ∀ i j, i < j → ∃ g, fault f i j (three i j g) ≤ 1 / (N : ℝ)^2

theorem ThreeCounts.predict {f : Rules V} (t : ThreeCounts N f) : Predict N univ f := by
  intro i _ j _ h
  obtain ⟨g,v⟩ := t i j h
  exact ⟨_,three_segments i j g,v⟩

theorem size_bound (p : 2 ≤ N) : size N ≤ N^(N^3 + 9) := by
  let d := N^3 / 2 + 1
  have v : depthLimit N ≤ (1+4*N^2)*N^(N^3+2) := by
    have a := need_bound p d
    rw [← pow_mul] at a
    have s : 2*d ≤ N^3+2 := by unfold d; omega
    exact (Nat.le_add_right (need N d) _).trans
      (a.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) s)))
  have t : 1 ≤ N^2 := Nat.one_le_pow 2 N (by omega)
  have h : 10 ≤ N^4 := (by decide : 10 ≤ 2^4).trans (Nat.pow_le_pow_left p _)
  calc
    size N ≤ N*(2*((1+4*N^2)*N^(N^3+2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)
    _ ≤ N*(2*((5*N^2)*N^(N^3+2))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    _ = 10*(N^3*N^(N^3+2)) := by ring
    _ ≤ N^4*(N^3*N^(N^3+2)) := Nat.mul_le_mul_right _ h
    _ = N^(N^3+9) := by rw [pow_add N (N^3) 2,pow_add N (N^3) 9]; ring

end Window

open SimpleGraph

theorem erdos_86_three_counts {N n : ℕ} {H : Graph n} {ε : ℝ} (p : 2 ≤ N)
    (l : N^(N^3+9) ≤ n) (h : H ≤ cube n) (a : Window.ThreeCounts N (edgeRule H))
    (u : 6 ≤ (N : ℝ)*ε) (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    2*(squareCount (cube n) : ℝ) ≤ (N : ℝ)^4 * Window.depthLimit N * squareCount H ∧
      cycleGraph 4 ⊑ H :=
  erdos_86_three_intervals (by omega) ((Window.size_bound p).trans l) h a.predict u e

#print axioms Window.three_segments
#print axioms Window.size_bound
#print axioms erdos_86_three_counts
end Bounds86
