import ErdosGraph3.RamseyOptimalEscape

/-!
# Keeping short lengths exact and long lengths modulo two

After a cut, the lookup tables only distinguish lengths below
four or six and the parity of the remaining lengths. The tie flag
for the two sides is retained separately.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

def Agree (D a b : ℕ) := a = b ∨ (D ≤ a ∧ D ≤ b ∧ a%2 = b%2)

lemma Agree.down (v : Agree D a b) (p : k ≤ D) : Agree k a b := by
  unfold Agree at *
  omega

lemma Agree.fold (v : Agree D a b) : foldAt D a = foldAt D b := by
  unfold Agree at v
  unfold foldAt
  split_ifs <;> omega

lemma Agree.plus (v : Agree D a b) (i : ℕ) : Agree D (a+i) (b+i) := by
  unfold Agree at *
  omega

lemma Agree.minus (v : Agree D a b) (p : k+i ≤ D) : Agree k (a-i) (b-i) := by
  unfold Agree at *
  omega

structure Same (s s' : Tag) : Prop where
  len : Agree 4 s.l s'.l
  lo : Agree 6 s.p s'.p
  hi : Agree 6 s.q s'.q
  tie : s.p = s.q ↔ s'.p = s'.q
  field : s.b = s'.b

lemma Same.grade (e : Same s s') : s.grade = s'.grade := by
  have h := e.lo
  unfold Agree at h
  have g : s.p = 2 ↔ s'.p = 2 := by omega
  simp only [Tag.grade,g,e.field]

lemma Same.direct (e : Same s s') (M : Masks) : directBit M s = directBit M s' := by
  have ⟨i,j,k,w,q⟩ := e
  have v := j.fold
  unfold Agree at i j k
  have y : 4 ≤ s.l ↔ 4 ≤ s'.l := by omega
  have z : s.p < 6 ↔ s'.p < 6 := by omega
  have u : (s.p+s.q)%2 = (s'.p+s'.q)%2 := by omega
  by_cases h : 4 ≤ s.l
  · simp only [directBit,h,y.mp h,if_true,e.grade,u]
  have a : ¬ 4 ≤ s'.l := mt y.mpr h
  have b : s.l = s'.l := by omega
  simp only [directBit,a,if_false,b,v,z,ne_eq,w,q]

lemma Same.simple (e : Same s s') (M : Masks) (z : Bool) :
    simple M z s = simple M z s' := by
  have l := e.len
  have p := e.lo
  unfold Agree at l p
  have j : s.l = 0 ∧ s.p = 2 ↔ s'.l = 0 ∧ s'.p = 2 := by omega
  simp only [Optimal.simple,Tag.cherry,decide_eq_true_eq,j,e.field,e.direct]

lemma Same.inner (e : Same s s') (M : Masks) (z : Bool) :
    inner M z s = inner M z s' := by
  simp only [Optimal.inner,secondBit,e.len.fold,e.lo.fold,e.grade]

lemma Same.add (e : Same s s') (i : ℕ) : Same (s.add i) (s'.add i) :=
  ⟨e.len.plus i,e.lo,e.hi,e.tie,e.field⟩

#print axioms Same.simple
#print axioms Same.inner
end Bounds562.Step.Optimal
