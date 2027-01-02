import ErdosGraph3.SplitDeleteLosses

/-!
# Factoring off a mask on the leaves

After deleting all incident edges and triples the centre depends on
a disjoint set of variables. The whole leaf mask factors off with
its exact mean, without any loss involving the graph caps.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

variable {O Z : Finset I}

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem On.mul (s : On a f) (t : On a g) : On a (fun x => f x * g x) :=
  fun x y u => congrArg₂ (· * ·) (s x y u) (t x y u)

theorem apart (u : On Z f) (v : On O g) (h : Disjoint Z O) (S : I → Law X) :
    integral S (fun x => f x * g x) = integral S f * integral S g := by
  have y (x z : I → X) : g (Graph.refresh Z x z) = g x := by
    exact v _ _ fun i hi => by
      simp [Graph.refresh,show i ∉ Z from fun l => disjoint_left.mp h l hi]
  unfold integral
  rw [← Graph.resample S Z (fun x => f x * g x)]
  simp only [u.fixed,y,right,left]

def centre (S : I → Law X) (g : (I → X) → ℝ)
    (G W : Finset I → (I → X) → ℝ) (U T : Finset (Finset I)) (O : Finset I) :=
  integral S (fun x => g x * layers W (host T O) x * layers G (host U O) x)

theorem Triples.factor (t : Triples S U T G W L D p η ε)
    (u : On Z f) (v : On O g) (h : Disjoint Z O) :
    count S f g G W (host U O) (host T O) =
      integral S f * centre S g G W U T O := by
  unfold count density mix
  simp only [mul_assoc]
  have w := (v.mul (host_on t.simple O)).mul (host_on t.graph.simple O)
  have q := apart u w h S
  unfold centre
  simpa only [mul_assoc] using q

#print axioms apart
#print axioms Triples.factor
end Bounds562.Star.Delete
