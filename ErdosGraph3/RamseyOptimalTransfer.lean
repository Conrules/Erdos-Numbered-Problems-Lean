import ErdosGraph3.RamseyOptimalSimilar

/-!
# Coupling cuts under an additional split

If two records can be coupled, then adding an outer core
with smaller side at most four preserves the coupling.
Apply it to each of the four alternatives in the inner test.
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

lemma Tag.ok.lower (o : s.ok) : 4 ≤ s.total := by
  obtain ⟨a,b,_⟩ := o
  unfold Tag.total
  omega

lemma Tag.ok.bound (o : s.ok) : s.grade ≤ cap s.total := by
  have m := Tag.ok.lower o
  obtain ⟨a,b,q⟩ := o
  have v : 0 < s.b → 4 ≤ s.q := by
    unfold cap at q
    split_ifs at q <;> omega
  unfold Tag.grade cap
  have : s.total = s.l+s.p+s.q := rfl
  split_ifs <;> omega

lemma Tag.ok.raise (o : s.ok) (i : ℕ) (a : 2 ≤ j) (b : j ≤ 4) :
    (s.raised i j).ok := ⟨a,b.trans o.lower,o.bound⟩

lemma Similar.raised (e : Similar s s') (i : ℕ) (a : 2 ≤ j) (b : j ≤ 4) :
    Similar (s.raised i j) (s'.raised i j) := by
  have q := e.residue
  have w := e.large
  refine ⟨Or.inl rfl,Or.inl rfl,?_,e.same.grade,e.valid.raise i a b,
    e.valid'.raise i a b,?_,?_,?_⟩
  · change Agree 8 s.total s'.total
    unfold Agree
    omega
  · simp only [Tag.raised]
    omega
  · change (i+j+s.total)%4 = (i+j+s'.total)%4
    omega
  change i+j+s.total = i+j+s'.total ∨ _
  change _ ∨ (10 ≤ i+j+s.total ∧ 10 ≤ i+j+s'.total)
  omega

lemma Similar.direct (e : Similar s s') (a : h ≤ 2) :
    directTest M z h s' → directTest M z h s :=
  e.find a fun g => g.simple _ _

lemma Similar.promote (e : Similar s s') (a : h ≤ 2) :
    promoteTest M z h i s' → promoteTest M z h i s :=
  e.find a fun g => (g.add _).simple _ _

theorem Similar.inside (e : Similar s s') (a : h ≤ 2) (b : 2 ≤ j)
    (c : i+j ≤ h+2) : insideTest M z h i j s' → insideTest M z h i j s := by
  simp only [insideTest,Bool.or_eq_true,Bool.and_eq_true]
  rintro (((w|w)|⟨l,w⟩)|⟨l,w⟩)
  · exact .inl (.inl (.inl ((e.raised i b (by omega)).direct a w)))
  · exact .inl (.inl (.inr (e.find (by omega) (fun g => g.inner _ _) w)))
  · exact .inl (.inr ⟨l,e.promote (by omega) w⟩)
  exact .inr ⟨l,e.promote (by omega) w⟩

#print axioms Similar.raised
#print axioms Similar.inside
end Bounds562.Step.Optimal
