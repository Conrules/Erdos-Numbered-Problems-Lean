import ErdosGraph3.LocalMooreAttach

/-!
# Rotating three distinguished vertices

From the current endpoint x, extend a path and join the new
endpoint to a. Rotate (a,b,c) to (b,c,a). The required distance
and nonadjacency conditions are invariant under this operation.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t d i j : ℕ}

structure Turn (G : SimpleGraph V) (x a b c : V) : Prop where
  apart : Apart G {x,a}
  xa : x ≠ a
  xb : x ≠ b
  xc : x ≠ c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  next : ¬ G.Adj x b
  first : ¬ G.Adj a b
  second : ¬ G.Adj b c
  third : ¬ G.Adj c a

variable {a b c : V}

lemma apart_pair (u : ¬ G.Adj x a) (v : ∀ z, G.Adj x z → G.Adj a z → False) :
    Apart G {x,a} := by
  intro p q i j e
  simp only [mem_insert,mem_singleton] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact (e rfl).elim
  · exact ⟨u,v⟩
  · exact ⟨fun g => u g.symm,fun z i j => v z j i⟩
  exact (e rfl).elim

lemma Turn.rotate (f : Turn G x a b c) :
    Turn (add G {x,a}) none (some b) (some c) (some a) := by
  have r : ¬ (add G {x,a}).Adj none (some b) := by
    change b ∉ ({x,a} : Finset V)
    simp [f.xb.symm,f.ab.symm]
  have v : ¬ (add G {x,a}).Adj none (some c) := by
    change c ∉ ({x,a} : Finset V)
    simp [f.xc.symm,f.ac.symm]
  refine ⟨apart_pair r ?_,by simp,by simp,by simp,by simp [f.bc],by simp [f.ab.symm],
    by simp [f.ac.symm],v,f.second,f.third,f.first⟩
  rintro (_|z) i j
  · exact i
  change z ∈ ({x,a} : Finset V) at i
  change G.Adj b z at j
  simp only [mem_insert,mem_singleton] at i
  rcases i with rfl|rfl
  · exact f.next j.symm
  exact f.first j.symm

lemma start : Turn Order15.graph 0 10 3 6 := by
  have h : ∀ z, z ∈ Order15.hood 0 → z ∈ Order15.hood 10 → False := by decide
  refine ⟨apart_pair ?_ h,by decide,by decide,by decide,by decide,by decide,by decide,
    ?_,?_,?_,?_⟩
  all_goals unfold Order15.graph; dsimp; decide
#print axioms Turn.rotate
#print axioms start
end Bounds667.Moore
