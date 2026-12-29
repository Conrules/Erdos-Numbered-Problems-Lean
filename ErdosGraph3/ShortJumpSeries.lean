import ErdosGraph3.ShortJumpTests

/-!
# An explicit chain of overlapping intervals

The final tabulated prime is beyond the range where the
analytic interval estimate begins. Each line extends the
verified range to the next prime in the chain.
-/

noncomputable section
namespace Bounds766.Sampling
open scoped Classical

variable {k l n m p r a b : ℕ}

set_option maxHeartbeats 3000000 in
lemma through1789 : Covers 100 1789 := by
  have h := start 100
  have h := h.append (p := 113) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 137) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 167) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 199) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 241) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 293) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 359) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 439) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 523) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 643) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 787) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 967) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1187) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1459) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1789) (by decide) (by decide) (by decide +kernel) (by decide)
  exact h

set_option maxHeartbeats 3000000 in
lemma through38971 : Covers 100 38971 := by
  have h := through1789
  have h := h.append (p := 2179) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 2677) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 3271) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 4021) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 4943) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 6079) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 7477) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 9187) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 11299) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 13883) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 17053) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 20963) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 25771) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 31687) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 38971) (by decide) (by decide) (by decide +kernel) (by decide)
  exact h

set_option maxHeartbeats 3000000 in
lemma through868639 : Covers 100 868639 := by
  have h := through38971
  have h := h.append (p := 47933) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 58943) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 72497) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 89153) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 109639) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 134851) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 165857) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 203999) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 250889) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 308587) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 379549) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 466819) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 574183) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 706229) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 868639) (by decide) (by decide) (by decide +kernel) (by decide)
  exact h

set_option maxHeartbeats 3000000 in
lemma through19381237 : Covers 100 19381237 := by
  have h := through868639
  have h := h.append (p := 1068409) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1314143) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1616359) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 1988113) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 2445371) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 3007789) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 3699533) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 4550411) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 5596999) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 6884279) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 8467639) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 10415191) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 12810667) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 15757117) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 19381237) (by decide) (by decide) (by decide +kernel) (by decide)
  exact h

set_option maxHeartbeats 3000000 in
lemma through54563969 : Covers 100 54563969 := by
  have h := through19381237
  have h := h.append (p := 23838887) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 29321827) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 36065833) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 44360963) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := h.append (p := 54563969) (by decide) (by decide) (by decide +kernel) (by decide)
  exact h

#print axioms through54563969
end Bounds766.Sampling
