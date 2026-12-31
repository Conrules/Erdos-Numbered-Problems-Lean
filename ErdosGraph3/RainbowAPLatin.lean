import ErdosGraph3.RainbowAPHalves

/-!
# A repeated opposite colour forces a four-term progression

Write the right vertex as m+y and impose y+h=x+d
for d in a progression-free set. Use colour x−d with
a fixed offset. If opposite edges have the same colour,
the four differences, in the right order, are the terms
of an arithmetic progression.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

def band (m h : ℕ) (S : Finset ℕ) (x y : Fin n) : Prop :=
  x.val < m ∧ m ≤ y.val ∧ ∃ d ∈ S, y.val+h = m+x.val+d

def paint (m b h : ℕ) (x y : Fin n) : Fin n :=
  let i := x.val + b - 1 - (y.val+h-(m+x.val))
  if p : i < n then ⟨i,p⟩ else x

lemma bip (n m h : ℕ) (S : Finset ℕ) : Bip (band (n := n) m h S) :=
  fun _ _ _ a b => Nat.not_lt.mpr a.2.1 b.1

lemma paint_value (p : n = m+b) (a : x.val < m) (s : d < b)
    (e : y.val+h = m+x.val+d) :
    (paint m b h x y).val + d + 1 = x.val+b := by
  have u : x.val+b-1-(y.val+h-(m+x.val)) < n := by omega
  unfold paint
  rw [dif_pos u]
  dsimp
  omega

lemma painted (p : n = m+b) (t : S ⊆ range b) (e : band m h S x y) :
    ∃ d ∈ S, y.val+h = m+x.val+d ∧ (paint m b h x y).val + d + 1 = x.val+b := by
  obtain ⟨a,_,d,g,k⟩ := e
  exact ⟨d,g,k,paint_value p a (mem_range.mp (t g)) k⟩

lemma latin (p : n = m+b) (t : S ⊆ range b) (f : FourFree S) (h : ℕ) :
    Latin (band (n := n) m h S) (paint m b h) where
  row := by
    intro x y v a b e
    obtain ⟨d,_,u,w⟩ := painted p t a
    obtain ⟨l,_,i,k⟩ := painted p t b
    rw [e] at w
    exact Fin.ext (by omega)
  col := by
    intro x z y a b e
    obtain ⟨d,_,u,w⟩ := painted p t a
    obtain ⟨l,_,i,k⟩ := painted p t b
    rw [e] at w
    exact Fin.ext (by omega)
  opp := by
    intro x z y v a b g j e
    obtain ⟨d,r,u,w⟩ := painted p t a
    obtain ⟨l,s,i,k⟩ := painted p t b
    obtain ⟨o,q,c,_⟩ := painted p t g
    obtain ⟨y',m,h,_⟩ := painted p t j
    rw [e] at w
    have z' := f m r s q (by omega) (by omega)
    exact Fin.ext (by omega)

#print axioms bip
#print axioms paint_value
#print axioms latin
end Bounds810.AP
