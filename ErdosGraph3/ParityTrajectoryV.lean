import ErdosGraph3.ParityCoverNext
import ErdosGraph3.ParityV132Cover

/-!
# Edge parameters for the 61·2^t+10 family

The two recurrences for the sum of the marked degrees and the
total size of all zones have constant terms -60 and +39. Thus
twice the edge count is 1331·3^t−222·2^t+99.
-/

namespace Bounds1013.Parity
open Bounds1011

def TrajectoryV (t : ℕ) : Prop :=
  ∃ (I V : Type) (_ : Fintype V) (_ : Fintype I)
    (L : Cover I V) (_ : DecidableRel L.G.Adj) (_ : ∀ i, DecidablePred (L.zone i))
    (_ : DecidableRel L.apart),
    Tri L.G ∧ Height L.face (7+t) ∧ Fintype.card I = 8 ∧ L.marked = 18 ∧
    L.internal = 78 ∧ L.memberships = 18 ∧ L.pairs = 57 ∧
    Fintype.card V = 61*2^t+10 ∧ L.inc = 237*2^t+60 ∧
    L.volume + 39 = 348*2^t ∧ darts L.G + 222*2^t = 1331*3^t+99

theorem trajectoryV (t : ℕ) : TrajectoryV t := by
  induction t with
  | zero =>
    refine ⟨V132.I,V132.V,inferInstance,inferInstance,V132.L,inferInstance,inferInstance,
      inferInstance,V132.free,V132.obstruction,Fintype.card_fin _,V132.marked,
      V132.internal,V132.memberships,V132.apart_count,Fintype.card_fin _,V132.incident,?_,?_⟩
    · rw [V132.volume]
      decide
    · rw [V132.count]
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

set_option maxHeartbeats 600000 in
theorem trajectoryV_seed (t : ℕ) :
    ∃ e, Seed (8+t) (244*2^t+10) e (122*2^t-8) (61*2^t) ∧
      2*e + 888*2^t = 11979*3^t+99 := by
  classical
  obtain ⟨I,V,ft,fi,L,dg,dz,da,hf,hh,hr,hm,hi,hu,hp,hv,ha,hb,he⟩ := trajectoryV t
  have hpos : 0 < (2:ℕ)^t := Nat.two_pow_pos _
  have hn := L.order
  have hm' := L.invariant
  have ha' := L.inc_step
  have hb' := L.volume_step
  have he' := L.count
  have hd := L.lift.count
  have hc := count_darts L.lift.lift.G
  rw [show 8+t = 7+t+1 by omega]
  refine ⟨L.lift.lift.G.edgeFinset.card,?_,by omega⟩
  have hc' : 2 * L.lift.lift.G.edgeFinset.card + 2*L.lift.inc =
      3*darts L.lift.G + 2*L.lift.volume := by rw [← hc]; exact hd
  clear hc hd ha' hb' he' he ha hb hi hu hp
  apply L.lift.seed L.copies (fun _ => True) (L.free hf)
  · exact L.height hh
  · exact L.independent
  · intro x _ hx _ hx'
    rw [L.plain_copies _ hx] at hx'
    contradiction
  · clear hc'
    omega
  · exact hc'
  · clear hc'
    omega
  · clear hc'
    have := L.size_copies
    simp only [show size (fun _ : I => True) = Fintype.card I by simp [size]]
    omega

#print axioms trajectoryV
#print axioms trajectoryV_seed
end Bounds1013.Parity
