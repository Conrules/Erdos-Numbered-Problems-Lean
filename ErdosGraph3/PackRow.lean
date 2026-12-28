import ErdosGraph3.PackSample

/-!
# Updating an unplaced neighbour

If a red neighbour of the selected point becomes unusable, set its weight
to zero. Divide the weights of the surviving sites by their own survival
probabilities. The updated mass of every test set has the correct mean.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

def Law.raised (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (u : V) : ℝ :=
  w u / (1 - P.hit G u)

def Law.row (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (z u : V) : ℝ :=
  if G.Adj z u then 0 else P.raised G w u

def Law.loss (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (U : Finset V) (z : V) : ℝ :=
  mass (near G U z) (P.raised G w)

def Law.Safe (P : Law B) (G : SimpleGraph V) : Prop :=
  ∀ u ∈ B, P.hit G u ≤ 1/2

lemma Law.Light.safe (h : P.Light G n D M) (host : Host G B n D J)
    (q : Room n D J M a d t) : P.Safe G :=
  fun _ hu => (h.hit _ hu).trans (q.fraction host.dp host.pos)

lemma Law.Safe.pos (h : P.Safe G) {u : V} (hu : u ∈ B) : 0 < 1 - P.hit G u := by
  linarith [h u hu]

lemma Law.row_eq (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (z u : V) :
    P.row G w z u = P.raised G w u - (if G.Adj u z then P.raised G w u else 0) := by
  by_cases h : G.Adj z u
  · simp [Law.row,h,h.symm]
  simp [Law.row,h,show ¬ G.Adj u z from fun e => h e.symm]

lemma Law.loss_eq (P : Law B) (G : SimpleGraph V) (w : V → ℝ) (U : Finset V) (z : V) :
    mass U (P.row G w z) = mass U (P.raised G w) - P.loss G w U z := by
  unfold Law.loss mass near
  rw [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases h : G.Adj z u <;> simp [Law.row,h]

lemma Law.Safe.keep (h : P.Safe G) (w : V → ℝ) {u : V} (hu : u ∈ B) :
    P.avg (fun z => P.row G w z u) = w u := by
  have e : P.avg (fun z => if G.Adj u z then P.raised G w u else 0) =
      P.hit G u * P.raised G w u := by
    unfold Law.avg Law.hit mass near
    rw [Finset.sum_mul,sum_filter]
    exact sum_congr rfl fun z _ => by by_cases hz : G.Adj u z <;> simp [hz]
  simp_rw [Law.row_eq]
  rw [P.sub,P.constant,e,← one_sub_mul,Law.raised,mul_div_cancel₀ _ (h.pos hu).ne']

lemma Law.Safe.mass_eq (h : P.Safe G) (w : V → ℝ) (sub : U ⊆ B) :
    P.avg (fun z => mass U (P.row G w z)) = mass U w := by
  unfold mass
  rw [P.swap U (fun z u => P.row G w z u)]
  exact sum_congr rfl fun u hu => h.keep w (sub hu)

lemma Law.Safe.zero (h : P.Safe G) (w : V → ℝ) (sub : U ⊆ B) :
    P.avg (fun z => mass U (P.row G w z) - mass U w) = 0 := by
  rw [P.sub,h.mass_eq w sub,P.constant,sub_self]

#print axioms Law.loss_eq
#print axioms Law.Safe.zero
end Bounds567.Packing
