import ErdosGraph3.LatinWord

/-!
# A complete search over permutations with restrictions on positions

One can impose an entry test and an additional test on the completed
row. We will use this for a normal form and then for extending a pair.
-/

namespace Bounds811.Latin
abbrev Test := ℕ → ℕ → Bool

def generate (f : Test) (g : Row → Bool) : ℕ → ℕ → Row → List Row
  | 0, _, a => if g a then [a] else []
  | n+1, i, a =>
    (List.range 8).flatMap fun j =>
      if f i j && digit a.2 j == 0 then generate f g n (i+1) (write a i j) else []

def pool (f : Test) (g : Row → Bool) := generate f g 8 0 (0,0)

private theorem extend (p : Perm) {f : Test} {g : Row → Bool}
    (allowed : ∀ i : I, f i (p i) = true) (test : ∀ b, Records b p → g b = true)
    (n k : ℕ) (sz : k+n = 8) (a : Row) (ha : Prefix p k a) :
    ∃ b ∈ generate f g n k a, Records b p := by
  induction n generalizing k a with
  | zero =>
    have h : Records a p := by
      have : k = 8 := by omega
      subst k
      exact ha
    exact ⟨a,by simp [generate,test a h],h⟩
  | succ n ih =>
    let i : I := ⟨k,by omega⟩
    obtain ⟨b,hb,e⟩ := ih (k+1) (by omega) (write a k (p i))
      (Prefix.add (k := i) ha)
    refine ⟨b,?_,e⟩
    rw [generate]
    refine List.mem_flatMap.mpr ⟨(p i).val,List.mem_range.mpr (p i).isLt,?_⟩
    have hole : digit a.2 (p i) = 0 := (ha i).2.trans (if_neg (Nat.lt_irrefl k))
    have ok : f k (p i) = true := allowed i
    simp only [ok,hole,beq_self_eq_true,Bool.and_self,if_true]
    exact hb

theorem complete (p : Perm) {f : Test} {g : Row → Bool}
    (allowed : ∀ i : I, f i (p i) = true) (test : ∀ b, Records b p → g b = true) :
    ∃ b ∈ pool f g, Records b p :=
  extend p allowed test 8 0 rfl (0,0) (blank p)

end Bounds811.Latin
