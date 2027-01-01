import ErdosGraph3.CliqueEarCuts
import ErdosGraph3.CliqueEarPressure

/-!
# Two opposing cliques would permit two pivots

A large subset of each clique consists of vertices
with small closed neighbourhoods. Select overlapping
neighbourhoods so the simultaneous removal of two
roots fits in the known linear Ramsey gap.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


def Has (C : SimpleGraph W) (S : Finset W) (n : ℕ) :=
  ∃ X ⊆ S, C.IsClique (X : Set W) ∧ #X = n

lemma Has.opposite (h : Has C S n) (a : Blocked C S n b₀)
    (b : Pressure C S n b₀) (t : 3 ≤ n) : Has Cᶜ S n := by
  obtain ⟨X,i,c,rfl⟩ := h
  exact a.blue i c t (b.large i t)

lemma Has.low (h : Has C S n) (a : Blocked C S n b₀) (b : Blocked Cᶜ S n b₀)
    (q : High C S n) (p : 128 ≤ n) :
    ∃ T ⊆ S, C.IsClique (T : Set W) ∧ 15 ≤ #T ∧ ∀ v ∈ T, Cheap C S n v := by
  obtain ⟨X,i,c,rfl⟩ := h
  obtain ⟨T,j,l,u⟩ := (a X i c le_rfl).many b (q.large i) (by omega)
  exact ⟨T,j.trans i,fun _ k _ m => c (j k) (j m),by omega,u⟩

variable [Nonempty W]

theorem opposite (g : Failure n G A B C S b₀) (h : Failure n H L M Cᶜ S b₀)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (a : High C S n) (b : High Cᶜ S n) (u : Has C S n) (v : Has Cᶜ S n) : False := by
  have e := obstruct g k p r a
  have f := obstruct h m p r b
  obtain ⟨T,i,c,t,z⟩ := u.low e f a p
  obtain ⟨U,j,d,y,w⟩ := v.low f (by rwa [compl_compl]) b p
  obtain ⟨x,l,y',q,o⟩ := overlap i j c d t y
  exact pair_cut g h k m p r (i l) (j q) (z x l) (w y' q) o

#print axioms Has.opposite
#print axioms Has.low
#print axioms opposite
end Bounds545.Ear
