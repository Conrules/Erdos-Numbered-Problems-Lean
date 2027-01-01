import ErdosGraph3.ChromaTutteLabel
import ErdosGraph3.ChromaTuttePart

/-!
# Bounding the missing edges without an edge colouring

Suppose a graph on k+1+t vertices is not k-colourable
and has complementary maximum degree at most t. There
are at most t(t+1) nonedges. The proof uses a Tutte cut
and the savings over the surviving components.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V]

lemma trim (p : ¬ G.Colorable k) (w : Fintype.card V + d = 2*k)
    (b : Capped Gᶜ t) :
    links Gᶜ univ univ + (d+2)*(t+1) ≤ Fintype.card V * (t+1) := by
  obtain ⟨A,W,f,e,g⟩ := labels p w
  have l := b.label f g
  have a := b.cut A
  have u := Nat.mul_le_mul_right (t+1) e
  have s := congrArg (· * (t+1)) (card_add_card_compl A)
  linarith only [l,a,u,s,Nat.zero_le (#A)]

theorem missing (p : ¬ G.Colorable k) (r : Fintype.card V = k+1+t)
    (b : Capped Gᶜ t) : links Gᶜ univ univ ≤ 2*t*(t+1) := by
  by_cases h : t < k
  · have u := trim p (d := k-1-t) (by omega) b
    have w : Fintype.card V = 2*t+(k-1-t+2) := by omega
    rw [w,add_mul (2*t)] at u
    exact Nat.le_of_add_le_add_right u
  have u := b.cost univ univ
  rw [card_univ] at u
  have v : Fintype.card V ≤ 2*(t+1) := by omega
  exact u.trans ((Nat.mul_le_mul_right _ v).trans_eq (by ring))

#print axioms trim
#print axioms missing
end Bounds87.Separator
