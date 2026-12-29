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
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

/-- A small exceptional part and a remainder admitting an order
with controlled two-step counts. No restriction is imposed here on
the cross edges between the two parts. -/
def SplitOrder (H : SimpleGraph W) (T : Finset W) (L : ℝ) (d e : ℕ) : Prop :=
  ∃ E ⊆ T, (#E:ℝ) ≤ L ∧ Degenerate H E e ∧ LightOrder H (T \ E) d ((d:ℝ)*L)

lemma SplitOrder.restrict (a : SplitOrder H T L d e) (sub : E ⊆ T) :
    SplitOrder H E L d e := by
  obtain ⟨R,_,sz,lo,t⟩ := a
  refine ⟨E ∩ R,inter_subset_left,(Nat.cast_le.mpr (card_le_card inter_subset_right)).trans sz,
    lo.restrict inter_subset_right,?_⟩
  have s : E \ (E ∩ R) ⊆ T \ R := by
    intro z hz
    obtain ⟨v,w⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨sub v,fun r => w (mem_inter.mpr ⟨v,r⟩)⟩
  exact fun S b => t S (b.trans s)

variable [Fintype W] [DecidableRel H.Adj]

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

lemma Phase.split (h : Phase N r q β d) (edges : 2*#H.edgeFinset ≤ N)
    (low : Degenerate H T d) (tiny : Degenerate H (exceptional H T (r^64)) e) :
    SplitOrder H T (r^64) d e :=
  ⟨_,filter_subset _ _,h.exceptions edges T,tiny,
    (few_of_degree (pow_pos h.rp 64).le (after_exceptional H T (r^64)) d).order
      (low.restrict sdiff_subset)⟩

variable [Fintype V]

omit [Fintype W] [DecidableRel H.Adj] in
theorem Phase.join_split (h : Phase N r q β d) (k : Phase N r u γ e)
    (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ S, load G y ≤ 8*N)
    (split : SplitOrder H T (r^64) d e)
    (hx : x ∈ S) (fx : deg G S x = F) (lg : (N:ℝ) ≤ q*F)
    (many : γ ≤ #(partners G S x)) (sz : 3072*#T ≤ F) : Fits H G T S := by
  obtain ⟨E,_,ep,tiny,light⟩ := split
  have emb := k.small eq pos no (fun _ hy => loads _ (mem_filter.mp hy).1) many ep tiny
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
  apply h.large_order eq no (x := x) (fun _ hy => (mem_near.mp (b (cb hy))).2)
    room _ size light
  exact fun v hv => (Nat.cast_le.mpr ((deg_mono G cb v).trans (red v (cb hv)))).trans lim

theorem Phase.join (h : Phase N r q β d) (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ S, load G y ≤ 8*N)
    (edges : 2*#H.edgeFinset ≤ N) (low : Degenerate H T d)
    (hx : x ∈ S) (fx : deg G S x = F) (lg : (N:ℝ) ≤ q*F)
    (many : β ≤ #(partners G S x)) (sz : 3072*#T ≤ F) : Fits H G T S := by
  exact h.join_split h eq pos no loads (h.split edges low (low.restrict (filter_subset _ _)))
    hx fx lg many sz

#print axioms SplitOrder.restrict
#print axioms Phase.split
#print axioms Phase.join_split
#print axioms Phase.exceptions
#print axioms Phase.join
end Bounds567.Packing.Rare
