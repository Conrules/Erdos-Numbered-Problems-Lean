import ErdosGraph3.RareLarge

/-!
# The case of many partners

Place the exceptional vertices first. After deleting all sites in conflict
with them the remaining core still fits. Both copies lie in the outer set,
which will subsequently host the low-degree tail of the target.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]
variable [Fintype W] [DecidableRel H.Adj]

omit [Fintype V] in
lemma Phase.exceptions (h : Phase N r q β d) (edges : 2*#H.edgeFinset ≤ N)
    (T : Finset W) : (#(exceptional H T (r^64)):ℝ) ≤ r^64 := by
  let E := exceptional H T (r^64)
  apply le_of_mul_le_mul_right _ (pow_pos h.rp 64)
  calc
    _ = ∑ _x ∈ E, r^64 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ E, (deg H univ x:ℝ) := sum_le_sum (fun _ hx => (mem_filter.mp hx).2.le)
    _ ≤ (N:ℝ) := by
      exact_mod_cast (subcount (A := E) (deg H univ)).trans ((deg_sum H).le.trans edges)
    _ = _ := by rw [h.size,← pow_add]

theorem Phase.join (h : Phase N r q β d) (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ S, load G y ≤ 8*N)
    (edges : 2*#H.edgeFinset ≤ N) (low : Degenerate H T d)
    (hx : x ∈ S) (fx : deg G S x = F) (lg : (N:ℝ) ≤ q*F)
    (many : β ≤ #(partners G S x)) (sz : 3072*#T ≤ F) : Fits H G T S := by
  let E := exceptional H T (r^64)
  have ep : (#E:ℝ) ≤ r^64 := h.exceptions edges T
  have sub : E ⊆ T := filter_subset _ _
  have emb := h.small eq pos no (fun _ hy => loads _ (mem_filter.mp hy).1) many ep
    (low.restrict sub)
  have fp : 0 < F := by exact_mod_cast pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  obtain ⟨B,b,half,k,mom,red⟩ := local_cut eq (loads x hx) (near G S x)
    (fun _ hy => (mem_near.mp hy).2) fx fp
  obtain ⟨I,si,fit,C,cb,lost,cross⟩ := clear b emb
  have keep := h.retain lg half lost ep
  apply glue si (cb.trans (b.trans near_subset)) cross fit
  have room : (N:ℝ) ≤ 4*q*#C := by
    have c : (F:ℝ) ≤ 4*#C := by exact_mod_cast keep
    linarith only [lg,mul_le_mul_of_nonneg_left c h.qp.le]
  have lim := h.limit lg fp mom
  have size : 768*#(T \ E) ≤ #C := by
    have a : #(T \ E) ≤ #T := card_le_card sdiff_subset
    omega
  apply h.large eq no (x := x) (fun _ hy => (mem_near.mp (b (cb hy))).2)
    room _ size (low.restrict sdiff_subset) (after_exceptional H T (r^64))
  exact fun v hv => (Nat.cast_le.mpr ((deg_mono G cb v).trans (red v (cb hv)))).trans lim

#print axioms Phase.exceptions
#print axioms Phase.join
end Bounds567.Packing.Rare
