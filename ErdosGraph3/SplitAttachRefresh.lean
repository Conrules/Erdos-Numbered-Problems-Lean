import ErdosGraph3.SplitAttachResponse

/-!
# Upper tests with a fixed complement of fresh leaves

Freeze the exceptional positions and refresh every other leaf.
The tested kernel may depend on the fresh leaves and the centre,
while the surviving factor sees the frozen coordinates and the
centre. The leaf event may inspect the entire tuple.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Law X}
  {K G U : (I → X) → V → ℝ} {D : Finset I} {w : ℝ}

theorem mask_avg (σ : Law X) (f : X → ℝ) (P : X → Prop) :
    avg σ f P = mean σ (fun x => ind (P x) * f x) := by
  simp [avg,mean,ind,ite_mul,mul_ite]

theorem refresh (h : Test μ (productLaw S) K c e) (p : 0 ≤ w)
    (g : ∀ x v, 0 ≤ G x v ∧ G x v ≤ w)
    (keep : ∀ x y, G (Graph.refresh D x y) = G x)
    (factor : ∀ x y v, U (Graph.refresh D x y) v = K y v * G x v) :
    Compare (productLaw S) (z μ U) (z μ G) c 0 (e*w) := by
  intro Q
  let R (x y : I → X) := ind (Q (Graph.refresh D x y))
  have step (x : I → X) :
      mean (productLaw S) (fun y => R x y * z μ U (Graph.refresh D x y)) ≤
      c * mean (productLaw S) (fun y => R x y * z μ G (Graph.refresh D x y)) + e*w := by
    have j := h (R x) (G x) w p (fun _ => ⟨ind_pos _,ind_le _⟩) (g x)
    have fac (y : I → X) : U (Graph.refresh D x y) = fun v => K y v * G x v :=
      funext (factor x y)
    simp only [z,keep,fac,right]
    simpa only [val,mul_assoc] using j
  have f := mean_mono (productLaw S) step
  rw [mean_add,left,mean_const] at f
  rw [mask_avg,mask_avg,zero_mul,add_zero,← Graph.resample S D,
    ← Graph.resample S D (fun y => ind (Q y) * z μ G y)]
  exact f

theorem repack {Z : Type} (k : ℕ) (x : Block Z k) : pack k (entry k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Block Z k × Block Z k at x
    change (pack k (entry k x.1),pack k (entry k x.2)) = x
    rw [ih,ih]

theorem pull_mean (T : Laws X k) (f : (idx k → X) → ℝ) :
    mean (draw k T) (fun x => f (entry k x)) = mean (productLaw (entry k T)) f :=
  mean_project T (Function.Embedding.refl _) f

theorem Compare.pull {T : Laws X k} {f g : (idx k → X) → ℝ}
    (t : Compare (productLaw (entry k T)) f g c b e) :
    Compare (draw k T) (fun x => f (entry k x)) (fun x => g (entry k x)) c b e := by
  intro Q
  have j := t (fun y => Q (pack k y))
  rw [mask_avg,mask_avg,event,← pull_mean,← pull_mean,← pull_mean] at j
  simp only [repack] at j
  rw [mask_avg,mask_avg,event]
  exact j

#print axioms refresh
#print axioms repack
#print axioms Compare.pull
end Bounds562.Star.Attach
