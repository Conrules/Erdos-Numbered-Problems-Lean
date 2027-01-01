import ErdosGraph3.RamseyEquivalentDirected

/-!
# A four-leaf rule and the first exponential jump

Use the input on monotone four-leaf minors. Colour the balanced
tree false and the remaining two shapes true. In either colour
a compatible tree with at least two leaves has two directed minors
covering it with two leaves of overlap. The two targets can differ.
-/

noncomputable section
namespace Bounds562.Step.Spine
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r i j : ℕ} {S : Finset (Word n)} {p q t u : Shape}
  {c : Finset (Fin n) → Bool} {b : Bool}

def rule (t : Shape) : Option Bool :=
  if t = back 3 ∨ t = forth 3 then none
  else if t = join (back 1) (back 1) then some false else some true

lemma thin (h : Compatible rule 3 true t) : Comb t := by
  induction t with
  | tip => rfl
  | join p q v w =>
    by_cases l : p = tip
    · exact comb.mpr (.inl ⟨l,w (h.sub (.right (.refl _)))⟩)
    by_cases a : q = tip
    · exact comb.mpr (.inr ⟨a,v (h.sub (.left (.refl _)))⟩)
    have e := h _ (.both (pair l) (pair a)) rfl false (by decide)
    contradiction

theorem overlap (h : Compatible rule 3 b t) (z : t ≠ tip) :
    ∃ i j, Minor (back i) t ∧ Minor (forth j) t ∧ i+j = mass t := by
  cases b with
  | true => exact cover (thin h) z
  | false =>
    cases t with
    | tip => contradiction
    | join p q =>
      have l : ¬Minor (forth 2) p := by
        intro a
        have := h _ (.both a (Step.singleton q)) rfl true (by decide)
        contradiction
      have r : ¬Minor (back 2) q := by
        intro a
        have := h _ (.both (Step.singleton p) a) rfl true (by decide)
        contradiction
      obtain ⟨i,rfl⟩ := no_right l
      obtain ⟨j,rfl⟩ := no_left r
      exact ⟨i+1,j+1,.both (.refl _) (Step.singleton _),.both (Step.singleton _) (.refl _),
        by rw [mass,(back_size i).1,(forth_size j).1]⟩

theorem first (x : 2 ≤ k) (a : Avoid c 3 k b) : Avoid (route rule c) 4 (2*k-1) b := by
  intro S l g
  obtain ⟨t,f⟩ := formed (card_pos.mp (show 0 < #S by omega))
  have e := f.size
  obtain ⟨i,j,v,w,d⟩ := overlap (compatible f g) (by intro h; have := single.mpr h; omega)
  have b₁ := short a f g v (back_comb i) (by
    intro u m s
    obtain ⟨z,_,rfl⟩ := back_minor m
    rw [(back_size z).1] at s
    obtain rfl : z = 3 := by omega
    decide)
  have b₂ := short a f g w (forth_comb j) (by
    intro u m s
    obtain ⟨z,_,rfl⟩ := forth_minor m
    rw [(forth_size z).1] at s
    obtain rfl : z = 3 := by omega
    decide)
  rw [(back_size i).1] at b₁
  rw [(forth_size j).1] at b₂
  omega

theorem triple_step (x : 2 ≤ k) (y : 2 ≤ m) (h : Off (Fin n) 3 k m) :
    Off (Word n) 4 (2*k-1) (2*m-1) := by
  obtain ⟨d,i,j⟩ := h
  exact ⟨_,first x i,first y j⟩

theorem triple (x : 2 ≤ k) : 2^(R 3 k - 1) < R 4 (2*k-1) := by
  have v := predecessor (by omega : 0 < k) (by omega : 0 < k) 3
  rw [diagonal] at v
  exact off_diag.mp (triple_step x x v).power

#print axioms overlap
#print axioms first
#print axioms triple_step
#print axioms triple
end Bounds562.Step.Spine
