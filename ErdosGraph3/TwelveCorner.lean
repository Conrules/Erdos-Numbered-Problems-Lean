import ErdosGraph3.TwelveTransport
import Mathlib.Data.Finset.Card

/-!
# Lower certificates for a single incorrect entry

The marked entry is the top left one. Remaining rows and
columns are ordered. Thus 8 completions give 96 labelled
completions and 10 give 120.
-/

namespace Bounds811.Twelve

abbrev Record := I × I × I × I × I

def expand : Record → Tail I
  | (x,y,z,v,w) => (![x,y,z],![v,w])

def shrink (q : Tail I) : Record := (q.1 0,q.1 1,q.1 2,q.2 0,q.2 1)

theorem expand_inj : Function.Injective expand := by
  have h : Function.LeftInverse shrink expand := by
    rintro ⟨x,y,z,v,w⟩
    rfl
  exact h.injective

def valid (c : I) (k : ℕ) (s : List Record) :=
  decide (k ≤ s.length) && decide s.Nodup &&
    s.all fun r =>
      let q := expand r
      test (first 11 c q) q.1 (join 0 q.2)

open Finset in
theorem many_of {c : I} {k : ℕ} (s : List Record) (h : valid c k s) :
    Many 11 0 c k := by
  classical
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨s.toFinset.image expand,?_,?_⟩
  · rw [card_image_of_injective _ expand_inj,List.toFinset_card_of_nodup h.1.2]
    exact h.1.1
  intro q hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  exact of_test (h.2 r (List.mem_toFinset.mp hr))

#print axioms many_of
end Bounds811.Twelve
