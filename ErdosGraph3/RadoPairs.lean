import ErdosGraph3.RadoBoard
import ErdosGraph3.RadoBalance

/-!
# A checked lower bound on the cut after one deletion

The split of the shortfall between the two sides is unknown.
Minimize over all possible splits. Each side gives two lower bounds,
one from the zero-neighbour count and one from the coupled count.
-/

noncomputable section
namespace Bounds112.Finite
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A R : Finset V}
  {D : Board} {k r b v n : ℕ}

def side (D : Board) (k r v : ℕ) : ℕ :=
  if k < r then 0 else max (v - D.width r) (2*v - D.price (k+1) r)

def pairs (D : Board) (k b v : ℕ) : ℕ → ℕ
  | 0 => 4*v
  | r+1 => if k+1 < b-r then 4*v else
    min (side D k r v + side D k (b-r) v) (pairs D k b v r)

def cross (D : Board) (k b v : ℕ) := pairs D k b v (b/2+1)

theorem side_bound (prev : Earlier D k) (ok : prices D k = true)
    (h : Limited G (k+1) s) (m : Limited G k R)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R) :
    side D k (k+1- #A) #R ≤ edges G R A := by
  unfold side
  split
  · exact Nat.zero_le _
  next small =>
    have le := le_of_not_gt small
    obtain ⟨a,_⟩ := prev _ le _ _ (h.silent_limit sub ia rs dis)
    have c := single_count G R A
    have t := price_sound prev ok h m sub ia rs dis rfl le
    omega

theorem pairs_le (D : Board) (v : ℕ) (rn : r < n) (lo : b-r ≤ k+1) :
    pairs D k b v n ≤ side D k r v + side D k (b-r) v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pairs,if_neg (show ¬ k+1 < b-n by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ rn) with rfl|lt
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih lt)

theorem cross_le (D : Board) (v : ℕ) {p q : ℕ} (hp : p ≤ k+1) (hq : q ≤ k+1)
    (e : p+q = b) : cross D k b v ≤ side D k p v + side D k q v := by
  unfold cross
  rcases le_total p q with a|a
  · have m := pairs_le (k := k) (b := b) D v (show p < b/2+1 by omega) (by omega)
    rwa [show b-p = q by omega] at m
  · have m := pairs_le (k := k) (b := b) D v (show q < b/2+1 by omega) (by omega)
    rwa [show b-q = p by omega,add_comm (side D k q v)] at m

theorem cross_bound (prev : Earlier D k) (ok : prices D k = true)
    (h : Limited G (k+1) s) {x : V} (hx : x ∈ s) :
    cross D k (shortfall G (k+1) s x) #(leftOver G x s) ≤
      edges G (leftOver G x s) (rim G x s) := by
  obtain ⟨A,B,e,t,ai,bi⟩ := split_neighbours (s := rim G x s) h.free x
    (fun _ hy => (in_rim.mp hy).2)
  have z : A ∪ B ⊆ s := e ▸ rim_sub G x s
  obtain ⟨as',bs⟩ := union_subset_iff.mp z
  have rs := left_sub G x s
  have dis : Disjoint (A ∪ B) (leftOver G x s) := e ▸ rim_disjoint G x s
  obtain ⟨da,db⟩ := disjoint_union_left.mp dis
  have f := side_bound prev ok h (h.left hx) as' ai rs da
  have g := side_bound prev ok h (h.left hx) bs bi rs db
  have short := h.shortfall_add x
  rw [degree, ← e,card_union_of_disjoint t] at short
  have eq : k+1 - #A + (k+1 - #B) = shortfall G (k+1) s x := by
    have qa := h.cap _ as' ai
    have := h.cap _ bs bi
    omega
  rw [← e,edges_union G t]
  exact le_trans (cross_le D _ (Nat.sub_le ..) (Nat.sub_le ..) eq) (Nat.add_le_add f g)

#print axioms cross_bound
end Bounds112.Finite
