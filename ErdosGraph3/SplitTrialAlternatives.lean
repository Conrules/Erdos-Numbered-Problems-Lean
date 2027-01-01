import ErdosGraph3.SplitTrialRequest

/-!
# Necessary tests before installing a child class

An insertion only needs data at the receiver. A promotion is
triggered by a single changed law on the screen. Certified
extensions use fixed fresh laws, with the old laws ranging
over the entire retained screen at an extra log cost of one.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

variable {X : Type} [Fintype X] {μ ζ ξ : Law X}
  {E J : SimpleGraph X} {g : Prop}

variable {A : Request X}

def Insertion (t : Receiver A μ E) : Prop :=
  ∃ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T ∧ OnScreen T t.S ∧
    ∃ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W ∧
      ∃ U : Block X A.k → Prop, exp (-A.d)/2 < avg (draw A.k T) W U ∧
        ∀ x, U x → clique A.colour E A.k x ∧ low t.τ t.G t.B (5*t.a) A.k x

theorem Receiver.insert (t : Receiver A μ E) (l : 0 ≤ A.M) (v : Dom 1 ζ μ)
    (p : passes ζ t.screen) (w : ¬Rare A.family A.colour ζ A.r A.d A.k E) :
    Insertion t := by
  obtain ⟨T,_,u,j,g⟩ := packet_of_not_rare t.here t.there t.upper t.pos l
    t.mask p v t.sharp t.price t.child t.scale w
  exact ⟨T,u,j,g⟩

def Extension (A : Request X) (μ : Law X) (S : X → Prop) (E J : SimpleGraph X) :=
  ∃ Y : Laws X A.k, Fits A.U A.input A.k Y ∧
    ∀ T : Laws X A.k, Fits (A.r+1) μ A.k T → OnScreen T S →
      ∃ K : Block X (A.k+1) → ℝ, Fresh A.family A.b A.k T Y K ∧
        pr (draw A.k T) (Split.bad (draw A.k Y) A.b K (clique A.colour J A.k)
          (clique A.colour E (A.k+1))) ≤ exp (-A.h)

variable {S : X → Prop}

theorem Extension.lift (t : Extension A μ S E J) (v : Dom 1 ζ μ) (p : passes ζ S) :
    Extend A.family A.colour A.input ζ A.U A.r A.b A.h A.k E J := by
  obtain ⟨Y,b,w⟩ := t
  exact ⟨Y,b,fun T h => w T (h.lift v le_rfl) (fun i => passes_of_dom p (h i))⟩

def Promotion (A : Request X) (μ : Law X) (S : X → Prop) (J : SimpleGraph X) :=
  ∃ ξ : Law X, Dom (A.r+1) ξ μ ∧ passes ξ S ∧ A.δ < pairs ξ J

#print axioms Receiver.insert
#print axioms Extension.lift
end Bounds562.Trial
