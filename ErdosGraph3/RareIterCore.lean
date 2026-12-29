import ErdosGraph3.RareIterSpace

/-!
# Packing the second core and extending it

Return from the smaller core by ordinary greedy extension inside B.
Only vertices already belonging to the outer core are considered.
The local degree parameter D can be chosen after selecting B.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

variable [Fintype W]

lemma restore (red : ∀ y ∈ B, deg G B y ≤ D) (order : 2*#T ≤ #B)
    (small : Fits H G (T ∩ core H (#B) D) B) : Fits H G T B := by
  apply small.extend inter_subset_left red
  intro A sub large ne
  obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ A ⊆ T ∩ core H (#B) D from
    fun i => ne (Subset.antisymm i large))
  have h : 3 * D * deg H univ x ≤ #B := le_of_not_gt (fun q =>
    out (mem_inter.mpr ⟨sub hx,mem_filter.mpr ⟨mem_univ _,q⟩⟩))
  refine ⟨x,hx,out,?_⟩
  linarith only [Nat.mul_le_mul_right D (deg_mono H (subset_univ A) x),
    card_le_card sub,order,h,Nat.zero_le (#B)]

variable [Fintype V] [DecidableRel H.Adj]

theorem Phase.interior (h : Phase N r q β d) (big : 1024 ≤ log r)
    (eq : Fintype.card V = N) (no : ¬H5 ⊑ G) (adj : ∀ y ∈ B, G.Adj x y)
    (edges : 73728*#H.edgeFinset ≤ N) (low : Degenerate H T d)
    (lg : (N:ℝ) ≤ q*F) (half : F ≤ 2*#B) (sz : 3072*#T ≤ F)
    (red : ∀ y ∈ B, deg G B y ≤ D) (degree : (D:ℝ) ≤ 6*√q)
    (cap : 32*(d:ℝ)*D ≤ (F:ℝ)*log (log r)) : Fits H G T B := by
  by_cases g : 0 < D
  · let R := T ∩ core H (#B) D
    have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
    have a : (F:ℝ) ≤ 2*#B := by exact_mod_cast half
    have b : (0:ℝ) < #B := by linarith only [fp,a]
    have t : (#R:ℝ)*#B ≤ 6*(D:ℝ)*#H.edgeFinset := by
      exact_mod_cast (Nat.mul_le_mul_right (#B) (card_le_card
        (show R ⊆ core H (#B) D from inter_subset_right))).trans (core_volume H (#B) D)
    have v := h.iter_space big (by exact_mod_cast edges : 73728*(#H.edgeFinset:ℝ) ≤ N)
      lg a (Nat.cast_nonneg _) cap t
    have un : (#B:ℝ) ≤ N := by exact_mod_cast (card_le_univ B).trans_eq eq
    obtain ⟨room,sq⟩ := h.iter_room big lg a un (Nat.cast_nonneg _) degree cap v
    apply restore red (by omega)
    apply pack (host_of_pairs rfl b (by exact_mod_cast g : (0:ℝ) < D)
      (fun y hy => Nat.cast_le.mpr (red y hy)) sq (k := 1) zero_le_one (by norm_num) ?_)
      room (low.restrict inter_subset_left) le_rfl
    intro y hy z hz ne
    exact_mod_cast red_pair_inside no adj y hy z hz ne
  let _ : Nonempty V := ⟨x⟩
  exact greedy low red (by rw [Nat.eq_zero_of_not_pos g,mul_zero]; omega)

#print axioms restore
#print axioms Phase.interior
end Bounds567.Packing.Rare
