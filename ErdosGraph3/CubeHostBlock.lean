import ErdosGraph3.CubeFibresCount
import ErdosGraph3.CubeMinusEdgeIncidences

/-!
# Nearly full blocks between two triple fibres

A three-by-three block with at least eight incidences
contains the six-cycle obtained by deleting a matching.
We select the first missing pair, allowing an arbitrary
choice when all nine incidences are present.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

def missed (G : SimpleGraph V) (A B : Finset V) :=
  (A ×ˢ B).filter (fun e => ¬G.Adj e.1 e.2)

omit [Fintype V] in
lemma mem_missed : (x,y) ∈ missed G A B ↔ x ∈ A ∧ y ∈ B ∧ ¬G.Adj x y := by
  simp [missed,and_assoc]

lemma accounting (G : SimpleGraph V) (A B : Finset V) :
    arcs G A B + #(missed G A B) = #A*#B := by
  have w : arcs G A B = #((A ×ˢ B).filter (fun e => G.Adj e.1 e.2)) := by
    rw [arcs,card_filter,sum_product]
    exact sum_congr rfl fun x _ => into_sum G x B
  rw [w,missed,card_filter_add_card_filter_not,card_product]

lemma arc_le (G : SimpleGraph V) (A B : Finset V) :
    arcs G A B ≤ #A*#B := (Nat.le_add_right ..).trans_eq (accounting G A B)

lemma focus (r : #A = 3) (s : #B = 3) (h : 8 ≤ arcs G A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y → x = a ∧ y = b := by
  have n := accounting G A B
  rw [r,s] at n
  have t : #(missed G A B) ≤ 1 := by omega
  rcases (missed G A B).eq_empty_or_nonempty with e|⟨⟨a,b⟩,p⟩
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #A by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #B by omega)
    refine ⟨a,ha,b,hb,fun x hx y hy z => ?_⟩
    have w := mem_missed.mpr (show x ∈ A ∧ y ∈ B ∧ ¬G.Adj x y from ⟨hx,hy,z⟩)
    simp [e] at w
  obtain ⟨u,v,_⟩ := mem_missed.mp p
  exact ⟨a,u,b,v,fun _ hx _ hy z => Prod.mk.inj
    (card_le_one.mp t _ (mem_missed.mpr ⟨hx,hy,z⟩) _ p)⟩

omit [Fintype V] in
lemma triple (r : #A = 3) (p : a ∈ A) :
    ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨b,c,u,v,h⟩ := one_lt_card_iff.mp (show 1 < #(A.erase a) by
    rw [card_erase_of_mem p,r]; decide)
  obtain ⟨e,m⟩ := mem_erase.mp u
  obtain ⟨d,n⟩ := mem_erase.mp v
  exact ⟨b,m,c,n,e.symm,d.symm,h⟩

#print axioms accounting
#print axioms focus
#print axioms triple
end Bounds576.Host
