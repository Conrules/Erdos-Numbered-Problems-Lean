import ErdosGraph3.FivePalette
import ErdosGraph3.FiveHostTest

/-!
# Stability of prices and vectors on unused labels

A six-edge pattern is read below a cut r. The colour at the
seventh position may be arbitrarily large. All labels at or above
the cut have the same key, that of the reference label 9.
-/

namespace Bounds811.Five
open Finset
variable {m r : ℕ} {a b c d e f : C m}

structure Prefix (r : ℕ) (a b c d e f : C m) : Prop where
  lim : r ≤ 9
  ha : a.val < r
  hb : b.val < r
  hc : c.val < r
  hd : d.val < r
  he : e.val < r
  hf : f.val < r

namespace Prefix

theorem out (p : Prefix r a b c d e f) (t : C m) (ht : r ≤ t.val) :
    t ∉ [a,b,c,d,e,f] := by
  obtain ⟨_,ha,hb,hc,hd,he,hf⟩ := p
  intro h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem copy (p : Prefix r a b c d e f) :
    Prefix r (recode a) (recode b) (recode c) (recode d) (recode e) (recode f) := by
  obtain ⟨lim,ha,hb,hc,hd,he,hf⟩ := p
  exact ⟨lim,(Nat.mod_le _ _).trans_lt ha,(Nat.mod_le _ _).trans_lt hb,
    (Nat.mod_le _ _).trans_lt hc,(Nat.mod_le _ _).trans_lt hd,
    (Nat.mod_le _ _).trans_lt he,(Nat.mod_le _ _).trans_lt hf⟩

theorem same (p : Prefix r a b c d e f) (x : C m) (y : C 10) (h : x.val = y.val) :
    key7 a b c d e f x = key7 (recode a) (recode b) (recode c)
      (recode d) (recode e) (recode f) y := by
  obtain ⟨lim,ha,hb,hc,hd,he,hf⟩ := p
  exact recode_key7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

theorem right (p : Prefix r a b c d e f) (y : C 10) (hy : r ≤ y.val) :
    key7 (recode a) (recode b) (recode c) (recode d) (recode e) (recode f) y =
    key7 (recode a) (recode b) (recode c) (recode d) (recode e) (recode f) 9 :=
  fresh_key7 (p.copy.out y hy) (p.copy.out 9 p.lim)

theorem left (p : Prefix r a b c d e f) (x : C m) (hx : r ≤ x.val) :
    key7 a b c d e f x = key7 (recode a) (recode b) (recode c)
      (recode d) (recode e) (recode f) 9 := by
  let u : C m := ⟨r,hx.trans_lt x.isLt⟩
  let v : C 10 := ⟨r,Nat.lt_succ_of_le p.lim⟩
  exact (fresh_key7 (p.out x hx) (p.out u le_rfl)).trans
    ((p.same u v rfl).trans (p.right v le_rfl))

end Prefix
namespace Atlas
variable {D : Atlas 10} {lo : ℕ} {k : Host} {den : ℤ}

theorem Checked.price_prefix (ok : D.Checked lo k den) (hm : lo ≤ m)
    (hr : r ≤ m) (p : Prefix r a b c d e f) :
    0 ≤ ∑ t, (D.resize m).price a b c d e f t := by
  let P := D.price (recode a) (recode b) (recode c) (recode d) (recode e) (recode f)
  have ch := ok.fresh _ _ _ _ _ _ 9 (p.copy.out 9 p.lim)
  have non : 0 ≤ P 9 := ch.2.1
  have total : 0 ≤ addAll 10 P + ((lo:ℤ)-10)*P 9 := ch.2.2
  have eq := trim_sum ((D.resize m).price a b c d e f) P (P 9) hr
    (show r ≤ 10 by have := p.lim; omega)
    (fun x y h => by simp only [P,price,resize,p.same x y h])
    (fun x h => by simp only [P,price,resize,p.left x h])
    (fun y h => by simp only [P,price,p.right y h])
  rw [eq,Nat.cast_ofNat]
  rw [addAll_eq] at total
  linarith only [total,mul_le_mul_of_nonneg_right (show (lo:ℤ) ≤ m by exact_mod_cast hm) non]

theorem Checked.pair_prefix {g h i : C m} (ok : D.Checked lo k den)
    (hr : r ≤ m) (p : Prefix r a b c d e f) (q : Prefix r a b c g h i) :
    (D.resize m).pair a b c d e f g h i =
      D.pair (recode a) (recode b) (recode c) (recode d) (recode e) (recode f)
        (recode g) (recode h) (recode i) := by
  let v := fun (t : C 10) =>
    Pack.dot (D.vec (recode a) (recode b) (recode c) (recode d) (recode e) (recode f) t)
      (D.vec (recode a) (recode b) (recode c) (recode g) (recode h) (recode i) t)
  have zero : v 9 = 0 := by
    unfold v
    rw [(ok.fresh _ _ _ _ _ _ _ (p.copy.out 9 p.lim)).1,
        (ok.fresh _ _ _ _ _ _ _ (q.copy.out 9 q.lim)).1,ok.zero]
  unfold pair
  rw [addAll_eq,addAll_eq]
  have eq := trim_sum (fun t => Pack.dot ((D.resize m).vec a b c d e f t)
    ((D.resize m).vec a b c g h i t)) v (v 9) hr (show r ≤ 10 by have := p.lim; omega)
    (fun x y h => by simp only [v,vec,resize,p.same x y h,q.same x y h])
    (fun x h => by simp only [v,vec,resize,p.left x h,q.left x h])
    (fun y h => by simp only [v,vec,p.right y h,q.right y h])
  rw [zero,mul_zero,add_zero] at eq
  exact eq

#print axioms Checked.price_prefix
#print axioms Checked.pair_prefix
end Atlas
end Bounds811.Five
