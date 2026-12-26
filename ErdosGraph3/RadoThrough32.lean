import ErdosGraph3.RadoBatch31
import ErdosGraph3.RadoExact

/-!
# Erdős 112, finite upper bounds through n = 32

Each row also gives upper bounds on the total degree deficit at
every smaller order. Some last entries are zero. Thus even attaining
the upper bound one below the Ramsey threshold can force regularity.
-/

namespace Bounds112
open Bounds112.Finite Finset

theorem finite32 {j : ℕ} (hj : j ≤ 31) :
    directed (j+1) 3 ≤ data.width j + 1 := by
  rw [directed_three]
  exact checked31.upper hj

theorem erdos112_at_15 : directed 15 3 ≤ 185 :=
  (finite32 (j := 14) (by decide)).trans (by decide +kernel)

theorem erdos112_at_16 : directed 16 3 ≤ 209 :=
  (finite32 (j := 15) (by decide)).trans (by decide +kernel)

theorem erdos112_at_17 : directed 17 3 ≤ 235 :=
  (finite32 (j := 16) (by decide)).trans (by decide +kernel)

theorem erdos112_at_18 : directed 18 3 ≤ 262 :=
  (finite32 (j := 17) (by decide)).trans (by decide +kernel)

theorem erdos112_at_19 : directed 19 3 ≤ 291 :=
  (finite32 (j := 18) (by decide)).trans (by decide +kernel)

theorem erdos112_at_20 : directed 20 3 ≤ 320 :=
  (finite32 (j := 19) (by decide)).trans (by decide +kernel)

theorem erdos112_at_21 : directed 21 3 ≤ 352 :=
  (finite32 (j := 20) (by decide)).trans (by decide +kernel)

theorem erdos112_at_22 : directed 22 3 ≤ 385 :=
  (finite32 (j := 21) (by decide)).trans (by decide +kernel)

theorem erdos112_at_23 : directed 23 3 ≤ 419 :=
  (finite32 (j := 22) (by decide)).trans (by decide +kernel)

theorem erdos112_at_24 : directed 24 3 ≤ 455 :=
  (finite32 (j := 23) (by decide)).trans (by decide +kernel)

theorem erdos112_at_25 : directed 25 3 ≤ 493 :=
  (finite32 (j := 24) (by decide)).trans (by decide +kernel)

theorem erdos112_at_26 : directed 26 3 ≤ 532 :=
  (finite32 (j := 25) (by decide)).trans (by decide +kernel)

theorem erdos112_at_27 : directed 27 3 ≤ 572 :=
  (finite32 (j := 26) (by decide)).trans (by decide +kernel)

theorem erdos112_at_28 : directed 28 3 ≤ 614 :=
  (finite32 (j := 27) (by decide)).trans (by decide +kernel)

theorem erdos112_at_29 : directed 29 3 ≤ 657 :=
  (finite32 (j := 28) (by decide)).trans (by decide +kernel)

theorem erdos112_at_30 : directed 30 3 ≤ 701 :=
  (finite32 (j := 29) (by decide)).trans (by decide +kernel)

theorem erdos112_at_31 : directed 31 3 ≤ 748 :=
  (finite32 (j := 30) (by decide)).trans (by decide +kernel)

theorem erdos112_at_32 : directed 32 3 ≤ 795 :=
  (finite32 (j := 31) (by decide)).trans (by decide +kernel)

theorem Limited.last_deficit {V : Type} {G : V → V → Prop} {S : Finset V} {j : ℕ}
    (h : Limited G j S) (hj : j ≤ 31) : deficit G j S ≤ data.bound j #S :=
  (checked31 j hj G S h).2

theorem Limited.regular_of_zero {V : Type} {G : V → V → Prop} {S : Finset V} {j : ℕ}
    (h : Limited G j S) (hj : j ≤ 31) (endpt : data.bound j #S = 0) :
    ∀ x ∈ S, degree G x S = 2*j := by
  intro x hx
  have e := h.last_deficit hj
  rw [endpt,← h.total] at e
  have a : shortfall G j S x ≤ ∑ y ∈ S, shortfall G j S y :=
    single_le_sum (f := shortfall G j S) (fun _ _ => Nat.zero_le _) hx
  have := h.shortfall_add x
  omega

theorem regular13 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 12 S) (sz : #S = 140) :
    ∀ x ∈ S, degree G x S = 24 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular19 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 18 S) (sz : #S = 290) :
    ∀ x ∈ S, degree G x S = 36 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular25 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 24 S) (sz : #S = 492) :
    ∀ x ∈ S, degree G x S = 48 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular26 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 25 S) (sz : #S = 531) :
    ∀ x ∈ S, degree G x S = 50 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular28 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 27 S) (sz : #S = 613) :
    ∀ x ∈ S, degree G x S = 54 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular29 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 28 S) (sz : #S = 656) :
    ∀ x ∈ S, degree G x S = 56 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

theorem regular31 {V : Type} {G : V → V → Prop} {S : Finset V}
    (h : Limited G 30 S) (sz : #S = 747) :
    ∀ x ∈ S, degree G x S = 60 :=
  h.regular_of_zero (by decide) (by rw [sz]; decide +kernel)

#print axioms finite32
#print axioms erdos112_at_20
#print axioms erdos112_at_32
#print axioms regular13
end Bounds112
