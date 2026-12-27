import ErdosGraph3.ParityCoverNext
import ErdosGraph3.ParityCoverExamples

/-!
# Edge parameters along the 71-vertex family

At level t the graph has 31·2^t+9 vertices. The sum of the marked
degrees is 121·2^t+39, the sum of the zone sizes is 149·2^t−24,
and twice the number of edges is 419·3^t−56·2^t+63.
-/

namespace Bounds1013.Parity
open Bounds1011

def Trajectory (t : ℕ) : Prop :=
  ∃ (I V : Type) (_ : Fintype V) (_ : Fintype I)
    (L : Cover I V) (_ : DecidableRel L.G.Adj) (_ : ∀ i, DecidablePred (L.zone i))
    (_ : DecidableRel L.apart),
    Tri L.G ∧ Height L.face (6+t) ∧ Fintype.card I = 7 ∧ L.marked = 16 ∧
    L.internal = 56 ∧ L.memberships = 17 ∧ L.pairs = 41 ∧
    Fintype.card V = 31*2^t+9 ∧ L.inc = 121*2^t+39 ∧
    L.volume + 24 = 149*2^t ∧ darts L.G + 56*2^t = 419*3^t+63

theorem trajectory (t : ℕ) : Trajectory t := by
  induction t with
  | zero =>
    refine ⟨U71.I,U71.V,inferInstance,inferInstance,U71.L,inferInstance,inferInstance,
      inferInstance,U71.free,U71.obstruction,Fintype.card_fin _,U71.marked,
      U71.internal,U71.memberships,U71.apart_count,Fintype.card_fin _,U71.incident,?_,?_⟩
    · rw [U71.volume]
      decide
    · rw [U71.count]
      decide
  | succ t ih =>
    obtain ⟨I,V,ft,fi,L,dg,dz,da,hf,hh,hr,hm,hi,hu,hp,hv,ha,hb,he⟩ := ih
    refine ⟨I,L.Nodes,inferInstance,fi,L.lift,inferInstance,inferInstance,inferInstance,
      L.free hf,L.height hh,hr,L.invariant.trans hm,L.internal_step.trans hi,
      L.memberships_step.trans hu,L.pairs_step.trans hp,?_,?_,?_,?_⟩
    · have := L.order
      rw [pow_succ]
      omega
    · have := L.inc_step
      rw [pow_succ]
      omega
    · have := L.volume_step
      rw [pow_succ]
      omega
    · have := L.count
      rw [pow_succ,pow_succ]
      omega

theorem trajectory_seed (t : ℕ) :
    ∃ e, Seed (7+t) (124*2^t+9) e (62*2^t-7) (31*2^t) ∧
      2*e + 224*2^t = 3771*3^t+63 := by
  classical
  obtain ⟨I,V,ft,fi,L,dg,dz,da,hf,hh,hr,hm,hi,hu,hp,hv,ha,hb,he⟩ := trajectory t
  have hpos : 0 < (2:ℕ)^t := Nat.two_pow_pos _
  have hn := L.order
  have hm' := L.invariant
  have ha' := L.inc_step
  have hb' := L.volume_step
  have he' := L.count
  have hd := L.lift.count
  have hc := count_darts L.lift.lift.G
  rw [show 7+t = 6+t+1 by omega]
  refine ⟨L.lift.lift.G.edgeFinset.card,?_,by omega⟩
  apply L.lift.seed L.copies (fun _ => True) (L.free hf)
  · exact L.height hh
  · exact L.independent
  · intro x _ hx _ hx'
    rw [L.plain_copies _ hx] at hx'
    contradiction
  · omega
  · omega
  · omega
  · have := L.size_copies
    simp only [show size (fun _ : I => True) = Fintype.card I by simp [size]]
    omega

#print axioms trajectory
#print axioms trajectory_seed
end Bounds1013.Parity
