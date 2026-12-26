import ErdosGraph3.RadoPairs

/-!
# Integer certificates for the local optimization

If u vertices are present at independence bound k+1, a root with
shortfall b leaves v = u+b-(2k+3). Let J be the certified deficit
bound at (k,v), and e the certified lower bound on the cut.

In addition to e <= J+2v, a root selected by root_balance satisfies
  p (ub + e) + q H <= p (J+2v + b(2k+3-b)) + q ub
for any fixed p and q, where H is the current degree deficit.
The test excludes every b, either by the order bound, by this
inequality, or by the first cut condition. Taking q = 0 tests
nonexistence at the first forbidden order.
-/

noncomputable section
namespace Bounds112.Finite
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V}
  {D : Board} {k u v b p q H : ℕ}

def exclude (J e k u v b p q H : ℕ) : Bool :=
  decide (J+2*v < e) ||
    decide (p*(J+2*v + b*(2*k+3-b)) + q*(u*b) < p*(u*b+e)+q*H)

def choice (D : Board) (k u p q H b : ℕ) : Bool :=
  if u+b < 2*k+3 then true else
    let v := u+b-(2*k+3)
    exclude (D.bound k v) (cross D k b v) k u v b p q H

def test (D : Board) (k u p q H : ℕ) : Bool :=
  decide (D.width k + (2*k+3) < u) ||
  allLess (min (2*k+2) (D.width k + (2*k+3) - u) + 1)
    (choice D k u p q H)

theorem choice_sound (pass : test D k u p q H = true)
    (sz : v+2*k+3 = u+b) (lo : b ≤ 2*(k+1)) (hi : v ≤ D.width k) :
    exclude (D.bound k v) (cross D k b v) k u v b p q H = true := by
  rw [test,Bool.or_eq_true,decide_eq_true_eq] at pass
  have good := pass.resolve_left (by omega)
  have t := less_sound (f := choice D k u p q H) (x := b) good (by omega)
  rw [choice,if_neg (by omega),show u+b-(2*k+3) = v by omega] at t
  exact t

theorem actual_cost (h : Limited G (k+1) s) {x : V} (hx : x ∈ s) :
    edges G (leftOver G x s) (rim G x s) ≤
      deficit G k (leftOver G x s) + 2* #(leftOver G x s) ∧
    deficit G (k+1) s + edges G (leftOver G x s) (rim G x s) ≤
      deficit G k (leftOver G x s) + 2* #(leftOver G x s) + removed G (k+1) s x := by
  let t := leftOver G x s
  have pt : removed G (k+1) s x + ∑ y ∈ t, shortfall G (k+1) s y = deficit G (k+1) s :=
    (sum_sdiff (left_sub G x s)).trans h.total
  have mono : edges G t (rim G x s) + edges G t t ≤ edges G t s := by
    dsimp only [t]
    rw [← edges_union G (rim_disjoint G x s),rim_left]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (erase_subset ..))
  have z := h.partial_deficit t
  have d := (h.left hx).deficit_sum
  constructor
  · linarith only [mono,z,d,Nat.zero_le (∑ y ∈ t, shortfall G (k+1) s y)]
  · linarith only [pt,mono,z,d]

theorem test_sound (prev : Earlier D k) (ok : prices D k = true)
    (h : Limited G (k+1) s) (hs : 0 < #s) (target : H ≤ deficit G (k+1) s)
    (pass : test D k #s p q H = true) : False := by
  obtain ⟨x,hx,bal⟩ := h.root_balance hs p q
  let b := shortfall G (k+1) s x
  let v := #(leftOver G x s)
  have short : degree G x s + b = 2*(k+1) := h.shortfall_add x
  have sz : degree G x s + v + 1 = #s := left_card G hx
  obtain ⟨hi,db⟩ := prev k le_rfl _ _ (h.left hx)
  have m := choice_sound (v := v) (b := b) pass (by omega) (by omega) hi
  have cr := cross_bound prev ok h hx
  obtain ⟨cf,ca⟩ := actual_cost h hx
  rw [exclude,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    show 2*k+3-b = degree G x s+1 by omega] at m
  rcases m with lt|lt
  · exact lt.not_ge (cr.trans (cf.trans (Nat.add_le_add_right db _)))
  · have a : deficit G (k+1) s + cross D k b v ≤
        D.bound k v + 2*v + removed G (k+1) s x :=
      (Nat.add_le_add_left cr _).trans
        (ca.trans (Nat.add_le_add_right (Nat.add_le_add_right db _) _))
    linarith only [bal,lt,Nat.mul_le_mul_left p a,Nat.mul_le_mul_left q target]

#print axioms test_sound
end Bounds112.Finite
