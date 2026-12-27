import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs

/-!
# Encoding the rows of a Latin square of order eight

A row records a permutation and its inverse in two natural numbers.
Empty positions have value zero. All entries use four bits.
The search proof will only use completeness of the generator.
-/

namespace Bounds811.Latin
abbrev I := Fin 8
abbrev Perm := Equiv.Perm I
abbrev Row := ℕ × ℕ

def digit (w i : ℕ) := (w >>> (4*i)) % 16
def ins (w i v : ℕ) := w ||| (v <<< (4*i))

private theorem digit_ins (w i v j : ℕ) (h : v < 16) :
    digit (ins w i v) j = digit w j ||| if j = i then v else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  unfold digit ins
  rw [show 16 = 2 ^ 4 from rfl]
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases ht : t < 4
  · by_cases eq : j = i
    · subst j
      simp [ht]
    rcases lt_or_gt_of_ne eq with lt|lt
    · have e : ¬4*j+t ≥ 4*i := by omega
      simp [e,ht,eq]
    · have a : v < 2^(4*j+t-4*i) :=
        (show v < 2^4 from h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow a,ht,eq]
  · have a : v < 2^t :=
      (show v < 2^4 from h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    split <;> simp [ht,Nat.testBit_lt_two_pow a]

def read (a : Row) (i : ℕ) : ℕ := digit a.1 i - 1
def back (a : Row) (j : ℕ) : ℕ := digit a.2 j - 1
def write (a : Row) (i j : ℕ) : Row := (ins a.1 i (j+1),ins a.2 j (i+1))

def Prefix (p : Perm) (k : ℕ) (a : Row) : Prop :=
  ∀ i : I, digit a.1 i = (if i.val < k then (p i).val + 1 else 0) ∧
    digit a.2 (p i) = (if i.val < k then i.val + 1 else 0)

theorem blank (p : Perm) : Prefix p 0 (0,0) := by
  intro i
  simp [digit]

theorem Prefix.add {p : Perm} {k : I} {a : Row} (h : Prefix p k a) :
    Prefix p (k.val+1) (write a k (p k)) := by
  intro i
  simp only [write,digit_ins _ _ _ _ (show (p k).val+1 < 16 by omega),
    digit_ins _ _ _ _ (show k.val+1 < 16 by omega),(h i).1,(h i).2,
    Fin.val_inj,EmbeddingLike.apply_eq_iff_eq]
  rcases lt_trichotomy i k with lt|eq|lt
  · have a : i.val < k.val := lt
    simp only [if_pos a,if_pos (Nat.lt_succ_of_lt a),if_neg lt.ne,Nat.or_zero,and_self]
  · subst i
    simp
  · have a : k.val < i.val := lt
    simp only [if_neg (not_lt_of_ge a.le),if_neg (not_lt_of_ge (Nat.succ_le_of_lt a)),if_neg lt.ne',
      Nat.or_zero,and_self]

def Records (a : Row) (p : Perm) : Prop := Prefix p 8 a

theorem Records.fwd {p : Perm} {a : Row} (h : Records a p) (i : I) :
    read a i = (p i).val := by
  simp [read,(h i).1,i.isLt]

theorem Records.rev {p : Perm} {a : Row} (h : Records a p) (i : I) :
    back a i = (p.symm i).val := by
  have e := (h (p.symm i)).2
  simp only [Equiv.apply_symm_apply,Fin.is_lt,if_true] at e
  simp [back,e]

end Bounds811.Latin
