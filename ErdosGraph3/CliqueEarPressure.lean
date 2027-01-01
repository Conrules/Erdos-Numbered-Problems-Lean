import ErdosGraph3.CliqueEarMixed
import ErdosGraph3.CliqueEarCheap

/-!
# Only a one-vertex slack can distinguish the two attachments

A vertex with a sufficiently small closed neighbourhood
would leave a mixed problem after deleting one opposite
root. Thus a putative counterexample needs high degrees.
The argument uses the actual off-diagonal threshold.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


def Pressure (C : SimpleGraph W) (S : Finset W) (n : ℕ) (same : Bool) :=
  ∀ v ∈ S, 2*n-2+fee same < #(ball C S v)

lemma Pressure.high (a : Pressure C S n b₀) : High C S n :=
  fun v i => lt_of_le_of_lt (Nat.le_add_right _ _) (a v i)

lemma Pressure.large (a : Pressure C S #X b₀) (i : X ⊆ S) (m : 3 ≤ #X) :
    ∀ v ∈ X, #X-1+fee b₀ ≤ #(pool C S X v) := by
  intro v j
  have := ball_bound C S j
  have := a v (i j)
  omega

variable [Nonempty W] {b₁ : Bool}

theorem pressure (g : Failure n G A B C S b₀) (h : Failure n H L M Cᶜ S b₁)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n)
    (r : RamseyGaps.diag n ≤ #S)
    (w : R n (n-1) + (2*n-2) + fee b₀ ≤ #S) : Pressure C S n b₀ := by
  intro v j
  by_contra! u
  have c := complement C S v
  obtain ⟨D,d,l⟩ := h.next j
  have e := (reserve_le p).trans r
  rw [show n+n = #A+#D+1 by omega,reserve_step] at e
  have a : fee b₀ ≤ 1 := by cases b₀ <;> simp [fee]
  refine mixed (g.restrict (fun _ i => (mem_near.mp i).1)) l
    (by omega) (by omega) ?_ rfl
  rw [d,k,m]
  omega

omit [Nonempty W] in
lemma obstruct (g : Failure n G A B C S b₀) (k : #A = n) (p : 128 ≤ n)
    (r : RamseyGaps.diag n ≤ #S) (a : High C S n) :
    Blocked C S n b₀ := by
  have w : High C S #A := by rwa [k]
  have h := g.blocked (g.plenty ((reserve_le p).trans r) w)
  rwa [k] at h

#print axioms Pressure.high
#print axioms Pressure.large
#print axioms pressure
#print axioms obstruct
end Bounds545.Ear
