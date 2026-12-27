import ErdosGraph3.FiveHosts
import Mathlib.Tactic.Linarith

/-!
# Changing the palette on at most ten edge positions

First arrange the labels as a restricted growth string. The same
numbers can be read in the reference palette of size ten. A sum
over the entire palette is compared by cancelling the common
initial segment, after subtracting the value on a fresh label.
-/

namespace Bounds811.Five
open Finset
variable {m n r : ℕ}

theorem GrowsAt.bound {xs : List (C m)} (h : GrowsAt r xs) {x : C m} (hx : x ∈ xs) :
    x.val < r + xs.length := by
  induction xs generalizing r with
  | nil => simp at hx
  | cons a l ih =>
    rw [GrowsAt] at h
    rw [List.length_cons]
    rcases List.mem_cons.mp hx with rfl|hl
    · omega
    · have e := ih h.2 hl
      unfold bump at e
      omega

def recode (a : C m) : C 10 := ⟨a.val % 10, Nat.mod_lt _ (by decide)⟩

theorem recode_val {a : C m} (ha : a.val < 10) : (recode a).val = a.val :=
  Nat.mod_eq_of_lt ha

theorem trim_sum (u : C m → ℤ) (v : C n → ℤ) (b : ℤ) (hm : r ≤ m) (hn : r ≤ n)
    (same : ∀ x y, x.val = y.val → u x = v y)
    (hu : ∀ x, r ≤ x.val → u x = b) (hv : ∀ y, r ≤ y.val → v y = b) :
    (∑ x, u x) = (∑ y, v y) + ((m:ℤ)-n)*b := by
  have cut {q : ℕ} (f : C q → ℤ) (h : ∀ x, r ≤ x.val → f x = b) :
      (∑ x, (f x-b)) = ∑ x ∈ (univ : Finset (C q)).filter (fun x => x.val < r), (f x-b) := by
    symm
    apply sum_subset (filter_subset ..)
    intro x hx out
    rw [h x (le_of_not_gt (fun lt => out (mem_filter.mpr ⟨hx,lt⟩))),sub_self]
  have eq : (∑ x, (u x-b)) = ∑ y, (v y-b) := by
    rw [cut u hu,cut v hv]
    apply sum_bij (fun x hx => (⟨x.val,lt_of_lt_of_le (mem_filter.mp hx).2 hn⟩ : C n))
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val n) e)
    · intro y hy
      have lt := (mem_filter.mp hy).2
      exact ⟨⟨y.val,lt_of_lt_of_le lt hm⟩,mem_filter.mpr ⟨mem_univ _,lt⟩,Fin.ext rfl⟩
    · intro x hx
      rw [same x ⟨x.val,lt_of_lt_of_le (mem_filter.mp hx).2 hn⟩ rfl]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, C, Fintype.card_fin] at eq
  linarith only [eq]

theorem recode_key7 {a b c d e f : C m} (ha : a.val < 10) (hb : b.val < 10)
    (hc : c.val < 10) (hd : d.val < 10) (he : e.val < 10) (hf : f.val < 10)
    {x : C m} {y : C 10} (h : x.val = y.val) :
    key7 a b c d e f x = key7 (recode a) (recode b) (recode c)
      (recode d) (recode e) (recode f) y := by
  simp only [key7,key6,key5,key4,key3,key2,Fin.ext_iff,h,
    recode_val ha,recode_val hb,recode_val hc,recode_val hd,recode_val he,recode_val hf]

theorem fresh_key7 {a b c d e f x y : C m}
    (hx : x ∉ [a,b,c,d,e,f]) (hy : y ∉ [a,b,c,d,e,f]) :
    key7 a b c d e f x = key7 a b c d e f y := by
  simp at hx hy
  simp [key7,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2,
    hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,hy.2.2.2.2.1,hy.2.2.2.2.2]

namespace Atlas

def resize (D : Atlas 10) (m : ℕ) : Atlas m := ⟨D.rows,D.rowId,D.marginal,D.total⟩

theorem recode_entry (D : Atlas 10) {a b c d e f g h i : C m}
    (ha : a.val < 10) (hb : b.val < 10) (hc : c.val < 10)
    (hd : d.val < 10) (he : e.val < 10) (hf : f.val < 10)
    (hg : g.val < 10) (hh : h.val < 10) (hi : i.val < 10) :
    (D.resize m).entry a b c d e f g h i =
      D.entry (recode a) (recode b) (recode c) (recode d) (recode e)
        (recode f) (recode g) (recode h) (recode i) := by
  simp only [entry,resize,key9,key8,key7,key6,key5,key4,key3,key2,Fin.ext_iff,
    recode_val ha,recode_val hb,recode_val hc,recode_val hd,recode_val he,recode_val hf,
    recode_val hg,recode_val hh,recode_val hi]

end Atlas
#print axioms trim_sum
end Bounds811.Five
