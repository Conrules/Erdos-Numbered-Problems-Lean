import ErdosGraph3.FanPathExceptions

/-!
# Restrictions on the two directions of the marks

Consider a nonexceptional pair of neighbours y,z of x
with another common neighbour u. The incidences xy and xz
must both be marked at x, and cannot both be marked at
their other ends. With three common neighbours neither
other end can be marked.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

omit [Fintype V] in
lemma reversed (p : Bar G x y z u) (l : Wing G x z a b {x,y,z,u})
    (r : Wing G x y c d {a,b,x,y,z,u}) : fan ⊑ G := by
  have e : ({x,z,y,u} : Finset V) = {x,y,z,u} := by
    ext
    simp only [mem_insert,mem_singleton]
    tauto
  apply copy p.flip (a := a) (b := b) (c := c) (d := d)
  · rwa [e]
  rwa [e]

lemma forward (tid : Tidy G t) (no : ¬fan ⊑ G) (p : Bar G x y z u)
    (i : 10*t < #(row G 2 x y)) (j : 10*t < #(row G 2 x z)) :
    (row G t y x).Nonempty := by
  by_contra h
  have r : Fresh G x z {x,y,z,u} := by
    by_cases f : (row G t z x).Nonempty
    · obtain ⟨b,s⟩ := f
      obtain ⟨_,bx,m⟩ := mem_row.mp s
      have out : b ∉ ({x,y,z,u} : Finset V) := by
        simp only [mem_insert,mem_singleton,not_or]
        refine ⟨bx.symm,?_,?_,?_⟩
        · rintro rfl
          exact (tid.low p.xy).not_ge m
        · rintro rfl
          exact (tid.low p.xz).not_ge m
        intro e
        exact h ⟨b,mem_row.mpr ⟨by rw [e]; exact p.yu,bx,m⟩⟩
      obtain ⟨a,l⟩ := wing_right s out (card_le_four.trans_lt (by have := tid.large; omega))
      exact ⟨a,b,l⟩
    exact fresh_unmarked tid j (card_le_four.trans (by decide)) f
  obtain ⟨a,b,l⟩ := r
  obtain ⟨c,d,g⟩ := fresh_unmarked tid i
    (show #({a,b,x,y,z,u} : Finset V) ≤ 8 from card_le_six.trans (by decide)) h
  exact no (reversed p l g)

lemma with_partner (tid : Tidy G t) (p : Bar G x y z u) (r : v ∈ row G t x y)
    (f : v ∉ ({x,y,z,u} : Finset V)) (other : Fresh G x z {v,x,y,z,u}) : fan ⊑ G := by
  obtain ⟨a,b,l⟩ := other
  have g : v ∉ ({a,b,x,y,z,u} : Finset V) := by
    have va : v ≠ a := ne_of_mem_of_not_mem (by simp) l.freshA
    have vb : v ≠ b := ne_of_mem_of_not_mem (by simp) l.freshB
    exact mt mem_insert.mp (not_or.mpr ⟨va,mt mem_insert.mp (not_or.mpr ⟨vb,f⟩)⟩)
  obtain ⟨d,k⟩ := wing_left r g (card_le_six.trans_lt (by have := tid.large; omega))
  exact reversed p (l.weaken (subset_insert _ _)) k

lemma not_both (tid : Tidy G t) (no : ¬fan ⊑ G) (p : Bar G x y z u)
    (f : z ∉ near G t x y) (g : y ∉ near G t x z)
    (hy : (row G t x y).Nonempty) (hz : (row G t x z).Nonempty) : False := by
  obtain ⟨v,r,a,b⟩ := pick p f hy
  obtain ⟨w,s,c,_⟩ := pick p.flip g hz
  have out : w ∉ ({v,x,y,z,u} : Finset V) := by
    have wv : w ≠ v := ne_of_mem_of_not_mem s b
    simp only [mem_insert,mem_singleton,not_or] at c ⊢
    exact ⟨wv,c.1,c.2.2.1,c.2.1,c.2.2.2⟩
  obtain ⟨d,e⟩ := wing_left s out (card_le_five.trans_lt (by have := tid.large; omega))
  exact no (with_partner tid p r a ⟨w,d,e⟩)

#print axioms forward
#print axioms with_partner
#print axioms not_both
end Bounds766.Fan
