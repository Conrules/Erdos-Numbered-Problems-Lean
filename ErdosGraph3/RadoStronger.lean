import ErdosGraph3.RadoMoments
import ErdosGraph3.RadoCoupling
import ErdosGraph3.RadoEnvelope

/-!
# Strong induction on the silent set and the survivors

Use the smaller-independence estimates on Z whenever the independent
side is nonempty. If it is empty, the survivors already have a smaller
independence bound. Thus no circularity is needed even when r = k.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A R : Finset V} {k : ℕ}

namespace Quarter

def Estimate (G : V → V → Prop) (k : ℕ) (s : Finset V) : Prop :=
  (deficit G k s : ℝ) + W k * #s ≤ W k * P k

def Prior (G : V → V → Prop) (k : ℕ) : Prop :=
  ∀ j < k, ∀ t : Finset V, Limited G j t → Estimate G j t

theorem Estimate.order (h : Estimate G k s) : (#s : ℝ) ≤ P k := by
  have t : 0 < W k := by unfold W; positivity
  exact le_of_mul_le_mul_left (le_trans (le_add_of_nonneg_left (by positivity)) h) t

def charge (k b : ℝ) : ℝ :=
  4*k + 2*(k+1)*b + 0.05*b^2 - 0.58*k*b + 0.083*k^2 + 5.5*b + 10

theorem cost_pair {k p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cost k p + cost k q ≤ charge k (p+q) := by
  unfold cost charge
  linarith only [mul_nonneg hp hq]

end Quarter
open Quarter

theorem Limited.refined_cut (h : Limited G k s) (ih : Prior G k) (ord : (#R : ℝ) ≤ P k)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R) :
    2 * (#R : ℝ) ≤ edges G R A + cost k (k- #A : ℕ) := by
  let r := k- #A
  let Z := silent G R A
  let U := {y ∈ R | degree G y A = 1}
  have zs : Limited G r Z := h.silent_limit sub ia rs dis
  have rk : r ≤ k := Nat.sub_le ..
  have ar : (k : ℝ) - r = #A := by
    have eq : r + #A = k := Nat.sub_add_cancel (h.cap A sub ia)
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast ((add_comm _ _).trans eq).symm)
  have zo : (#Z : ℝ) ≤ P r := by
    rcases rk.eq_or_lt with e|e
    · rw [e]
      exact le_trans (by exact_mod_cast card_le_card (show Z ⊆ R from filter_subset ..)) ord
    · exact (ih r e Z zs).order
  have b : 2*(#Z : ℝ) + #U ≤ cost k r := by
    refine envelope (by positivity) (by exact_mod_cast rk) (by positivity) ?_ ?_
      (h := (deficit G r Z : ℝ)) ?_ ?_ zo ?_
    · have m := zs.order
      rw [show (r : ℝ)*(r+2) = r*r+2*r by ring]
      exact_mod_cast m
    · rw [ar]
      exact_mod_cast h.only_one sub ia rs dis
    · exact_mod_cast (show deficit G r Z ≤ 2*r* #Z by unfold deficit; exact Nat.sub_le ..)
    · rw [ar]
      exact_mod_cast h.coupled sub ia rs dis (r := r) rfl
    · intro i
      exact ih r (by exact_mod_cast i) Z zs
  have t : 2*(#R : ℝ) ≤ edges G R A + 2*(#Z : ℝ) + #U := by
    exact_mod_cast count_low_degrees G R A
  linarith only [t,b]

theorem Limited.refined_pair (h : Limited G (k+1) s) (ih : Prior G (k+1))
    {x : V} (hx : x ∈ s) :
    4 * (#(leftOver G x s) : ℝ) ≤ edges G (leftOver G x s) (rim G x s) +
      charge (k+1) (shortfall G (k+1) s x) := by
  obtain ⟨A,B,e,t,ai,bi⟩ := split_neighbours (s := rim G x s) h.free x
    (fun _ hy => (in_rim.mp hy).2)
  have z : A ∪ B ⊆ s := e ▸ rim_sub G x s
  obtain ⟨as',bs⟩ := union_subset_iff.mp z
  have rs := left_sub G x s
  have dis : Disjoint (A ∪ B) (leftOver G x s) := e ▸ rim_disjoint G x s
  obtain ⟨da,db⟩ := disjoint_union_left.mp dis
  have ord : (#(leftOver G x s) : ℝ) ≤ P (↑(k+1 : ℕ)) := by
    apply le_trans (ih k (Nat.lt_succ_self _) _ (h.left hx)).order
    rw [Nat.cast_succ]
    unfold P
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have f := h.refined_cut ih ord as' ai rs da
  have g := h.refined_cut ih ord bs bi rs db
  have short := h.shortfall_add x
  rw [degree, ← e,card_union_of_disjoint t] at short
  have eq : k+1 - #A + (k+1 - #B) = shortfall G (k+1) s x := by
    have qa := h.cap _ as' ai
    have := h.cap _ bs bi
    omega
  rw [← e,edges_union G t,← eq,Nat.cast_add,Nat.cast_add]
  rw [Nat.cast_succ] at f g
  have c := cost_pair (k := (k : ℝ)+1) (Nat.cast_nonneg (k+1- #A)) (Nat.cast_nonneg (k+1- #B))
  linarith only [f,g,c]

#print axioms Limited.refined_pair
end Bounds112
