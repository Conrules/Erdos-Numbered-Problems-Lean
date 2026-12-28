import ErdosGraph3.CubeGauge
import ErdosGraph3.CubeSlice

/-!
# Restricting additive state rules to faces

The coefficient state, the Boolean rule, and the exceptional words
are all restricted to the same exterior assignment. This preserves
the implication from a small state change to equal edge decisions
outside the exceptional words.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V M : Type*} [LinearOrder V] [AddCommMonoid M] {D : Gauge M}
  {I J : Finset V} {a : ArrayOf V M} {f : Rules V} {bad : ArrayOf V Prop} {ρ : ℝ}

def stateFace (I J x : Finset V) (a : ArrayOf V M) : ArrayOf V M :=
  fun i s => ∑ t ∈ (exterior I J x).powerset, a i (s ∪ t)

def pinBad (J : Finset V) (bad : ArrayOf V Prop) (x : Finset V) : ArrayOf V Prop :=
  fun i y => bad i (paste J y x)

theorem state_face (u : J ⊆ I) (a : ArrayOf V M) {i : V} (hi : i ∈ J) (x y : Finset V) :
    state J (stateFace I J x a) i y = state I a i (paste J y x) := by
  have d : Disjoint (bits J i y) (exterior I J x) :=
    (exterior_disjoint I J x).mono_left (fun _ h => (mem_bits.mp h).2.2)
  rw [state,state,bits_paste u hi,powerset_sum d]
  rfl

theorem Gauge.Stable.pin (h : D.Stable ρ I a f bad) (u : J ⊆ I) (x : Finset V) :
    D.Stable ρ J (stateFace I J x a) (pin J f x) (pinBad J bad x) := by
  intro i hi b hb c hc e y nb nc v z w
  dsimp only [pinBad] at v z
  dsimp only [Bounds86.pin]
  rw [state_face u a hi,state_face u a hi,paste_add_in hb,paste_add_in hc] at w
  rw [paste_add_in hb,paste_add_in hc]
  rw [paste_add_in hb] at v
  rw [paste_add_in hc] at z
  exact h i (u hi) b (u hb) c (u hc) e (paste J y x) (by simp [hb,nb])
    (by simp [hc,nc]) v z w

theorem Blind.pin (h : Blind I f) (u : J ⊆ I) (x : Finset V) :
    Blind J (pin J f x) := by
  intro i hi y
  dsimp only [Bounds86.pin]
  rw [paste_add_in hi,h i (u hi)]

theorem SquareFree.pin (h : SquareFree I f) (u : J ⊆ I) (x : Finset V) :
    SquareFree J (pin J f x) := by
  intro i hi j hj lt y ni nj
  dsimp only [Bounds86.pin]
  rw [paste_add_in hi,paste_add_in hj]
  exact h i (u hi) j (u hj) lt _ (by simp [hi,ni]) (by simp [hj,nj])

theorem Gauge.Layer.exact_face {k : ℕ} {r : ℝ}
    (h : D.Layer k 0 I a) (u : J ⊆ I) (x : Finset V) (hr : 0 ≤ r) :
    D.Layer k r J (stateFace I J x a) := by
  intro i hi b hb c hc e s hs ni nb nc t
  unfold stateFace
  refine (D.sum_gap _ _ _).trans (le_trans ?_ hr)
  refine sum_nonpos ?_
  intro y hy
  rw [insert_union,insert_union]
  have v := mem_powerset.mp hy
  have g := (exterior_disjoint I J x).mono_right v
  exact h i (u hi) b (u hb) c (u hc) e (s ∪ y)
    (union_subset (hs.trans u) (v.trans (exterior_sub I J x)))
    (by simp [ni,disjoint_left.mp g hi]) (by simp [nb,disjoint_left.mp g hb])
    (by simp [nc,disjoint_left.mp g hc])
    (t.trans (card_le_card subset_union_left))

#print axioms state_face
#print axioms Gauge.Stable.pin
#print axioms Gauge.Layer.exact_face
end Bounds86
