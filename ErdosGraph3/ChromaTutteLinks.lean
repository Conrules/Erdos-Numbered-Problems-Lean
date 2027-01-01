import ErdosGraph3.ChromaRamseyEdges

/-!
# Counting ordered pairs in a cut

Splitting an edge count along a set A costs at most
twice its degree sum. Outside A we will use the
partition into equal labels to save more.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

def links (G : SimpleGraph V) (S T : Finset V) :=
  ∑ x ∈ S, #(T.filter (G.Adj x))

def Capped (G : SimpleGraph V) (t : ℕ) :=
  ∀ x (T : Finset V), #(T.filter (G.Adj x)) ≤ t

lemma flip (G : SimpleGraph V) (S T : Finset V) : links G S T = links G T S := by
  simp only [links,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

lemma Capped.cost (h : Capped G t) (S T : Finset V) : links G S T ≤ #S*t := by
  simpa only [links,sum_const,smul_eq_mul] using
    sum_le_sum (s := S) (g := fun _ => t) fun x _ => h x T

lemma local_cap (G : SimpleGraph V) (S : Finset V) : links G S S + #S ≤ #S * #S := by
  have r (x : V) (i : x ∈ S) : #(S.filter (G.Adj x))+1 ≤ #S :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun e => G.irrefl (mem_filter.mp (e.symm ▸ i)).2⟩)
  simpa [links,sum_add_distrib] using sum_le_sum r

variable [Fintype V]

lemma split (G : SimpleGraph V) (S T : Finset V) :
    links G S T + links G Sᶜ T = links G univ T :=
  sum_add_sum_compl S (fun x => #(T.filter (G.Adj x)))

lemma Capped.cut (h : Capped G t) (S : Finset V) :
    links G univ univ ≤ 2 * #S * t + links G Sᶜ Sᶜ := by
  have a := h.cost S univ
  have b := h.cost S Sᶜ
  rw [←split G S univ,flip G Sᶜ univ,←split G S Sᶜ,two_mul,add_mul]
  omega

#print axioms flip
#print axioms Capped.cost
#print axioms local_cap
#print axioms Capped.cut
end Bounds87.Separator
