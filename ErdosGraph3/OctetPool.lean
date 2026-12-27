import ErdosGraph3.OctetPresence

/-!
# All possible fifth rows

The four faces containing the new row and three of the original
rows must all have priority at least r. Use the shorter upper
bounds as soon as their four or five inputs are known.
-/

namespace Bounds811.Octet
open Finset

def pool (r : ℕ) (q : Quad) : List Star :=
  (cuts.filter fun a => decide (r ≤ cap4 q.a q.b q.c a ∧ r ≤ cap4 q.a q.d q.e a ∧
    r ≤ cap4 q.b q.d q.f a)).flatMap fun a =>
  (cuts.filter fun b => decide (r ≤ cap5 q.a q.b q.c a b ∧
    r ≤ cap5 q.a q.d q.e a b ∧ r ≤ cap4 q.c q.e q.f b)).flatMap fun b =>
  (cuts.filter fun c => decide (r ≤ rank ⟨q.a,q.b,q.c,a,b,c⟩ ∧
    r ≤ cap5 q.b q.d q.f a c ∧ r ≤ cap5 q.c q.e q.f b c)).flatMap fun c =>
  (cuts.filter fun d => decide (r ≤ rank ⟨q.a,q.d,q.e,a,b,d⟩ ∧
    r ≤ rank ⟨q.b,q.d,q.f,a,c,d⟩ ∧ r ≤ rank ⟨q.c,q.e,q.f,b,c,d⟩) &&
    fifth q ⟨a,b,c,d⟩).map fun d => ⟨a,b,c,d⟩

variable {V : Type*} [Fintype V] {r : ℕ} (b : Base V) {x y : I}

theorem Base.mem_pool (h : Floor b.F r) (hx : b.Other x) :
    b.star x ∈ pool r b.first := by
  obtain ⟨t,u,v,w,z,g⟩ := b.ok
  obtain ⟨a,c,d,e⟩ := hx
  have h₀ := h b.i b.j b.k x ⟨t,u,v,a,c,d⟩
  have h₁ := h b.i b.j b.l x ⟨t,w,z,a,c,e⟩
  have h₂ := h b.i b.k b.l x ⟨u,w,g,a,d,e⟩
  have h₃ := h b.j b.k b.l x ⟨v,z,g,c,d,e⟩
  refine List.mem_flatMap.mpr ⟨b.F.wall b.i x,List.mem_filter.mpr
    ⟨b.F.valid _ _ a,decide_eq_true ⟨h₀.2.1,h₁.2.1,h₂.2.1⟩⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨b.F.wall b.j x,List.mem_filter.mpr
    ⟨b.F.valid _ _ c,decide_eq_true ⟨h₀.2.2,h₁.2.2,h₃.2.1⟩⟩,?_⟩
  refine List.mem_flatMap.mpr ⟨b.F.wall b.k x,List.mem_filter.mpr
    ⟨b.F.valid _ _ d,decide_eq_true ⟨h₀.1,h₂.2.2,h₃.2.2⟩⟩,?_⟩
  refine List.mem_map.mpr ⟨b.F.wall b.l x,List.mem_filter.mpr ⟨b.F.valid _ _ e,?_⟩,rfl⟩
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨h₁.1,h₂.1,h₃.1⟩,b.fifth ⟨a,c,d,e⟩⟩

def pairOK (r : ℕ) (q : Quad) (u v : Star) :=
  decide (
    r ≤ cap5 q.a u.a u.b v.a v.b ∧
    r ≤ cap5 q.b u.a u.c v.a v.c ∧
    r ≤ cap5 q.c u.b u.c v.b v.c ∧
    r ≤ cap5 q.d u.a u.d v.a v.d ∧
    r ≤ cap5 q.e u.b u.d v.b v.d ∧
    r ≤ cap5 q.f u.c u.d v.c v.d) &&
  cuts.any fun s => decide (
    r ≤ rank ⟨q.a,u.a,u.b,v.a,v.b,s⟩ ∧
    r ≤ rank ⟨q.b,u.a,u.c,v.a,v.c,s⟩ ∧
    r ≤ rank ⟨q.c,u.b,u.c,v.b,v.c,s⟩ ∧
    r ≤ rank ⟨q.d,u.a,u.d,v.a,v.d,s⟩ ∧
    r ≤ rank ⟨q.e,u.b,u.d,v.b,v.d,s⟩ ∧
    r ≤ rank ⟨q.f,u.c,u.d,v.c,v.d,s⟩) && sixth q u v s

theorem Base.pair_ok (h : Floor b.F r) (hx : b.Other x) (hy : b.Other y)
    (hne : x ≠ y) : pairOK r b.first (b.star x) (b.star y) := by
  obtain ⟨a,c,d,e⟩ := hx
  obtain ⟨a',c',d',e'⟩ := hy
  obtain ⟨t,u,v,w,z,g⟩ := b.ok
  unfold pairOK
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨(h _ _ _ _ ⟨t,a,c,a',c',hne⟩).2.2,
    (h _ _ _ _ ⟨u,a,d,a',d',hne⟩).2.2,
    (h _ _ _ _ ⟨v,c,d,c',d',hne⟩).2.2,
    (h _ _ _ _ ⟨w,a,e,a',e',hne⟩).2.2,
    (h _ _ _ _ ⟨z,c,e,c',e',hne⟩).2.2,
    (h _ _ _ _ ⟨g,d,e,d',e',hne⟩).2.2⟩,?_⟩
  refine List.any_eq_true.mpr ⟨b.F.wall x y,b.F.valid _ _ hne,?_⟩
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨(h _ _ _ _ ⟨t,a,c,a',c',hne⟩).1,
    (h _ _ _ _ ⟨u,a,d,a',d',hne⟩).1,
    (h _ _ _ _ ⟨v,c,d,c',d',hne⟩).1,
    (h _ _ _ _ ⟨w,a,e,a',e',hne⟩).1,
    (h _ _ _ _ ⟨z,c,e,c',e',hne⟩).1,
    (h _ _ _ _ ⟨g,d,e,d',e',hne⟩).1⟩,b.sixth ⟨a,c,d,e⟩ ⟨a',c',d',e'⟩ hne⟩

#print axioms Base.mem_pool
#print axioms Base.pair_ok
end Bounds811.Octet
