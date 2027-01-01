import ErdosGraph3.SquareThinContain

/-!
# Selecting edges by one bit per triangle

Attach each edge to its two endpoints and all their common
neighbours. In a four-cycle-free graph the three edges of a
triangle have the same tag. Select either the two edges at a
distinguished vertex or the opposite edge, according to its bit.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

def marked (T E : Finset V) := ∃ t : T.Nonempty, t.choose ∈ E

lemma is_marked (t : T.Nonempty) :
    marked T E ↔ t.choose ∈ E := by
  constructor
  · rintro ⟨u,h⟩
    exact h
  exact fun h => ⟨t,h⟩

variable [Fintype V]

def tag (G : SimpleGraph V) (E : Finset V) :=
  E ∪ (univ.filter fun z => ∀ x ∈ E, G.Adj x z)

lemma mem_tag :
    z ∈ tag G {x,y} ↔ z = x ∨ z = y ∨ G.Adj x z ∧ G.Adj y z := by
  simp [tag]

lemma same_tag (h : Thin G) (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj x z) :
    tag G {x,y} = {x,y,z} := by
  ext u
  rw [mem_tag,mem_insert,mem_insert,mem_singleton]
  exact or_congr_right (or_congr_right
    ⟨fun j => h a.ne j.1 j.2 c b,by rintro rfl;exact ⟨c,b⟩⟩)

def keep (G : SimpleGraph V) (σ : Finset (Finset V)) (E : Finset V) :=
  marked (tag G E) E ↔ tag G E ∈ σ

def switch (G : SimpleGraph V) (σ : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ keep G σ {x,y}
  symm := ⟨fun x y a => ⟨a.1.symm,by rw [pair_comm]; exact a.2⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

theorem thin_switch (h : Thin G) (σ : Finset (Finset V)) : Thin (switch G σ) :=
  fun _ _ _ _ e a b c d => h e a.1 b.1 c.1 d.1
#print axioms mem_tag
#print axioms same_tag
#print axioms thin_switch
end Bounds667.Square
