import ErdosGraph3.RareClear
import ErdosGraph3.RareResidual

/-!
# Packing the part of the core with bounded degree

The untouched set is still in a single red neighbourhood. Use the
positive-fraction theorem here, with degeneracy d and at most d r^64
visits per vertex at deletion. A maximum degree of r^64 suffices.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

lemma Phase.large_order (h : Phase N r q β d) (eq : Fintype.card V = N)
    (no : ¬H5 ⊑ G) (adj : ∀ y ∈ B, G.Adj x y)
    (size : (N:ℝ) ≤ 4*q*#B) (red : ∀ y ∈ B, (deg G B y:ℝ) ≤ 6*√q)
    (sz : 768*#T ≤ #B) (low : LightOrder H T d ((d:ℝ)*r^64)) :
    Fits H G T B := by
  have qp := h.qp
  have np := pos_of_mul_pos_right (h.xp.trans_le size) (by positivity : 0 ≤ 4*q)
  have un : (#B:ℝ) ≤ N := by exact_mod_cast (card_le_univ B).trans_eq eq
  have a := h.capacity size un np (t := #T) (by exact_mod_cast sz)
  have spread : (6*√q)^2 ≤ (#B:ℝ)*2 :=
    (le_mul_of_one_le_left (sq_nonneg _) h.one).trans a.square
  apply pack_linear (host_of_pairs rfl np (by positivity) red spread (k := 1) zero_le_one
    (by norm_num) ?_) a low le_rfl
  intro v hv z hz ne
  exact_mod_cast red_pair_inside no adj v hv z hz ne

lemma Phase.large (h : Phase N r q β d) (eq : Fintype.card V = N)
    (no : ¬H5 ⊑ G) (adj : ∀ y ∈ B, G.Adj x y)
    (size : (N:ℝ) ≤ 4*q*#B) (red : ∀ y ∈ B, (deg G B y:ℝ) ≤ 6*√q)
    (sz : 768*#T ≤ #B) (low : Degenerate H T d) (cap : ∀ y ∈ T, (deg H T y:ℝ) ≤ r^64) :
    Fits H G T B := by
  exact h.large_order eq no adj size red sz
    ((few_of_degree (pow_pos h.rp 64).le cap d).order low)

omit [Fintype V] in
lemma Phase.limit (h : Phase N r q β d) (lg : (N:ℝ) ≤ q*F) (pos : 0 < F)
    {k : ℕ} (mom : F*k^2 ≤ 24*N) : (k:ℝ) ≤ 6*√q := by
  have m : (F:ℝ)*k^2 ≤ 24*N := by exact_mod_cast mom
  have e : (k:ℝ)^2 ≤ 24*q := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < F by exact_mod_cast pos)
    linarith only [m,lg]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  nlinarith only [sq_sqrt h.qp.le,h.qp,e]

omit [Fintype V] in
lemma Phase.retain (h : Phase N r q β d) (lg : (N:ℝ) ≤ q*F)
    (sz : F ≤ 2*#B) (lost : #B ≤ #A + 3*#E) (few : (#E:ℝ) ≤ r^64) : F ≤ 4*#A := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have u : r^73 ≤ (F:ℝ) := (h.neighbourhood fp (h.short.trans lg)).2
  have e : 12*(#E:ℝ) ≤ F := by
    linarith only [few,u,h.pow_le (by decide : 64 < 73),pow_pos h.rp 64]
  have z : 12*#E ≤ F := by exact_mod_cast e
  omega

#print axioms Phase.large_order
#print axioms Phase.large
#print axioms Phase.limit
#print axioms Phase.retain
end Bounds567.Packing.Rare
