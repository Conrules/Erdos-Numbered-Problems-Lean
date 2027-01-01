import ErdosGraph3.ChromaStableBase
import ErdosGraph3.ChromaTutteLinks

/-!
# A critical set has few high-degree vertices at low average degree

The degree surplus over k is nonnegative at every
vertex. Consequently the number of vertices whose
degree is at least k+z is at most the total surplus
divided by z.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

open Separator

lemma split_links (G : SimpleGraph V) (e : T ⊆ S) (U : Finset V) :
    links G (S \ T) U + links G T U = links G S U :=
  sum_sdiff e

lemma charge (u : Critical G S k) (e : U ⊆ S) :
    #U*k ≤ links G U S := by
  unfold links
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := U) (f := fun _ => k) fun x i => u.degree (e i)

lemma excess (u : Critical G S k) (l : links G S S ≤ #S*(k+a))
    (e : U ⊆ S) (g : ∀ x ∈ U, k+z ≤ #(S.filter (G.Adj x))) :
    #U*z ≤ #S*a := by
  have t : #U*(k+z) ≤ links G U S := by
    unfold links
    simpa only [sum_const,smul_eq_mul] using sum_le_sum g
  have s := Nat.add_le_add (charge u (sdiff_subset (t := U))) t
  rw [split_links G e] at s
  have v := congrArg (· * k) (card_sdiff_add_card_eq_card e)
  linarith only [l,s,v]

lemma trim (u : Critical G S k) (l : links G S S ≤ #S*(k+a))
    (e : T ⊆ S) (h : #S*a ≤ q*z) (p : 0 < z) :
    ∃ B ⊆ T, #T ≤ #B+q ∧ Low G B (k+z) := by
  let U := S.filter fun x => k+z ≤ #(S.filter (G.Adj x))
  have i := excess u l (show U ⊆ S from filter_subset _ _) (z := z)
    (fun _ j => (mem_filter.mp j).2)
  have b : #U ≤ q := Nat.le_of_mul_le_mul_right (i.trans h) p
  refine ⟨T \ U,sdiff_subset,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left b _),?_⟩
  intro x m
  obtain ⟨w,t⟩ := mem_sdiff.mp m
  have f : #(S.filter (G.Adj x)) < k+z :=
    lt_of_not_ge fun r => t (mem_filter.mpr ⟨e w,r⟩)
  rw [ball_card G m]
  exact (card_le_card (filter_subset_filter _ (sdiff_subset.trans e))).trans_lt f

#print axioms charge
#print axioms excess
#print axioms trim
end Bounds87.Stable
