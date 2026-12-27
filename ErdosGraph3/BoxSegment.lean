import ErdosGraph3.BoxFastSide
import ErdosGraph3.BoxLower

/-!
# Checking a substitution table in segments

Segments contain all rows for a ≤ m < b, with m counted from
one. They may be checked independently, then concatenated. A
single strong induction on the remaining length proves the
colouring bound for the whole table.
-/

namespace Bounds609.Box

def rowTest (n : ℕ) (P : Plan) (m : ℕ) : Bool :=
  let q := P m
  let t := q.t
  let r := q.r
  let a := q.a
  let w := width n P
  decide (1 ≤ t ∧ 2 ≤ a ∧ t ≤ a ∧ (2 ≤ r → 4 ≤ a ∧ t+5 ≤ 2*a ∧ t+10 ≤ 3*a)) &&
  decide (r = 0 ∨ m < smallSide m t r a 0) &&
  decide (w m = w (m+t) + (total (fun j => w (2*m+2*j+r)) t + auxCost n m t r a P))

def Segment (n : ℕ) (P : Plan) (a b : ℕ) : Prop :=
  ∀ m, a ≤ m → m < b → rowTest n P m = true

variable {n m a b c d k : ℕ} {P : Plan}

theorem allBefore_of {p : ℕ → Bool} (h : ∀ i < n, p i = true) :
    allBefore p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBefore,Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega),h n (by omega)⟩

theorem of_rowTest (h : rowTest n P m) :
    test (width n P) m (P m).t (P m).r (P m).a := by
  simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨h.1.1,allBefore_of ?_⟩,?_⟩
  · intro i hi
    simp only [decide_eq_true_eq]
    rw [← smallSide_eq h.1.1.2.1 hi]
    exact lt_of_lt_of_le (h.1.2.resolve_left (by omega)) (smallSide_mono _ _ _ _ _)
  · exact h.2.trans (by rw [auxCost_eq h.1.1.2.1])

theorem segment_of (h : allBefore (fun j => rowTest n P (a+j)) (b-a)) :
    Segment n P a b := by
  intro i hi hj
  have := before h (i-a) (by omega)
  rwa [Nat.add_sub_of_le hi] at this

theorem Segment.append (h : Segment n P a b) (g : Segment n P b c) :
    Segment n P a c := by
  intro i hi hj
  rcases lt_or_ge i b with ht|ht
  · exact h i hi ht
  exact g i ht hj

theorem Segment.lower (h : Segment n P 1 b) (hn : 0 < n) (hb : n ≤ 2*b)
    (hd : width n P 1 = d) (hk : d ≤ k) : 2*n+1 ≤ f k := by
  have hc : checked n P := by
    apply allBefore_of
    intro i hi
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases he : n ≤ 2*(i+1)
    · exact Or.inl he
    exact Or.inr (of_rowTest (h _ (by omega) (by omega)))
  exact (certificate hn hc (by decide : 0 < 1)).lower hn (hd.le.trans hk)

#print axioms Segment.lower
end Bounds609.Box
