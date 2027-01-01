import ErdosGraph3.LocalMooreChain

/-!
# A two-vertex rotation for the five-vertex cap

A new endpoint links to the current endpoint and one of two
fixed vertices, alternating between them on successive steps.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

structure Toggle (G : SimpleGraph V) (x y z : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  first : ¬ G.Adj x y
  second : ¬ G.Adj y z
  bound : ∀ S, #(near G S x ∩ near G S y) ≤ 1

lemma Toggle.next (f : Toggle G x y z) :
    Toggle (add G {x,y}) none (some z) (some y) := by
  refine ⟨by simp,by simp,by simp [f.yz.symm],?_,fun h => f.second (G.adj_symm h),?_⟩
  · change z ∉ ({x,y} : Finset V)
    simp [f.xz.symm,f.yz.symm]
  let _ : DecidableEq (Option V) := fun a b => Classical.propDecidable (a=b)
  intro S
  suffices near (add G {x,y}) S none ∩ near (add G {x,y}) S (some z) ⊆ {some x} from
    (card_le_card this).trans (card_singleton _).le
  rintro (_|w) j
  · exact (show False from (mem_near.mp (mem_inter.mp j).1).2).elim
  have t : w ∈ ({x,y} : Finset V) := (mem_near.mp (mem_inter.mp j).1).2
  have a : G.Adj z w := (mem_near.mp (mem_inter.mp j).2).2
  rcases mem_insert.mp t with e|e
  · simp [e]
  exact (f.second ((mem_singleton.mp e) ▸ a.symm)).elim

lemma Toggle.indep (f : Toggle G x y z) {u v : V}
    (i : u ∈ ({x,y} : Finset V)) (j : v ∈ ({x,y} : Finset V)) (a : G.Adj u v) : False := by
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact G.irrefl a
  · exact f.first a
  · exact f.first a.symm
  exact G.irrefl a

lemma Toggle.noTri (f : Toggle G x y z) (h : Square.NoTri G) :
    Square.NoTri (add G {x,y}) := by
  rintro (_|u) (_|v) (_|w) a b c
  all_goals try exact a
  all_goals try exact b
  all_goals try exact c
  · exact f.indep a c b
  · exact f.indep a b c
  · exact f.indep c b a
  exact h a b c

lemma Toggle.pair (f : Toggle G x y z) {u v : V}
    (i : u ∈ ({x,y} : Finset V)) (j : v ∈ ({x,y} : Finset V)) (a : u ≠ v) (S : Finset V) :
    #(near G S u ∩ near G S v) ≤ 1 := by
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact (a rfl).elim
  · exact f.bound S
  · rw [inter_comm]
    exact f.bound S
  exact (a rfl).elim
#print axioms Toggle.next
#print axioms Toggle.noTri
#print axioms Toggle.pair
end Bounds667.Moore
