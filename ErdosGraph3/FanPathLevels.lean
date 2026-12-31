import ErdosGraph3.FanPathMarks

/-!
# Three or four common neighbours

At level three a single marked endpoint is enough for
one extension. At level four both extensions can be made
without a mark, using the additional common neighbours to
avoid the witnesses that have already been chosen.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

lemma neither (tid : Tidy G t) (no : ¬fan ⊑ G) (p : Bar G x y z u)
    (f : z ∉ near G t x y) (j : 10*t < #(row G 3 x z)) :
    ¬(row G t x y).Nonempty := by
  intro hy
  obtain ⟨v,r,a,_⟩ := pick p f hy
  apply no
  apply with_partner tid p r a
  apply fresh_many tid j (card_le_five.trans (by decide)) (R := {u}) (by simp)
  intro w hw wx _ wu
  apply tid.low
  have xv := (mem_row.mp r).1
  have xy := p.xy
  have xz := p.xz
  simp only [mem_insert,mem_singleton] at hw wu
  grind

lemma no_four (tid : Tidy G t) (no : ¬fan ⊑ G) (p : Bar G x y z u)
    (i : 10*t < #(row G 4 x y)) (j : 10*t < #(row G 4 x z)) : False := by
  have xy := p.xy
  have xz := p.xz
  have l : Fresh G x y {x,y,z,u} := by
    apply fresh_many tid i (card_le_four.trans (by decide)) (R := {u}) (by simp)
    intro w hw wx _ wu
    apply tid.low
    simp only [mem_insert,mem_singleton] at hw wu
    grind
  obtain ⟨a,b,f⟩ := l
  have r : Fresh G x z {a,b,x,y,z,u} := by
    apply fresh_many tid j (card_le_six.trans (by decide)) (R := {u,b})
      (Nat.add_le_add_right card_le_two _)
    intro w hw wx _ wu
    apply tid.low
    have xa := f.xa
    simp only [mem_insert,mem_singleton] at hw wu
    grind
  obtain ⟨c,d,g⟩ := r
  exact no (copy p f g)

#print axioms neither
#print axioms no_four
end Bounds766.Fan
