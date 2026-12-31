import ErdosGraph3.BicliqueLocalAvoid

/-!
# An edge contained in many copies

Orient the parts so that their first vertices are the endpoints
of the selected edge in a specified order.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

def rooted (G : SimpleGraph V) (n : ℕ) (x y : V) :=
  (allPairs G n).filter fun p => x ∈ p.1 ∧ y ∈ p.2

lemma mem_root {p : Finset V × Finset V} :
    p ∈ rooted G n x y ↔ #p.1 = n ∧ #p.2 = n ∧ joined G p.1 p.2 ∧ x ∈ p.1 ∧ y ∈ p.2 := by
  simp only [rooted,allPairs,mem_filter,mem_univ,true_and]
  tauto

lemma root_cover (G : SimpleGraph V) (S : Finset (Sym2 V)) (n : ℕ) (x y : V) :
    #(active (family G n) S s(x,y)) ≤ #(rooted G n x y) := by
  apply le_trans _ (card_image_le (s := rooted G n x y)
    (f := fun p => cross p.1 p.2))
  apply card_le_card
  intro B i
  obtain ⟨j,l,_⟩ := active_mem i
  obtain ⟨P,Q,p,q,h,rfl⟩ := mem_family.mp j
  rcases mem_cross.mp l with ⟨a,b⟩|⟨a,b⟩
  · exact mem_image.mpr ⟨(P,Q),mem_root.mpr ⟨p,q,h,a,b⟩,rfl⟩
  exact mem_image.mpr ⟨(Q,P),mem_root.mpr ⟨q,p,h.swap,b,a⟩,reverse _ _⟩

theorem crowded (h : arrows G n n) (p : 2 ≤ n) :
    ∃ x y, G.Adj x y ∧ (2:ℝ)^(n^2-1) < exp 1 * (n:ℝ)^2 * #(rooted G n x y) := by
  have u : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let z := (2:ℝ)^(n^2-1) / (exp 1 * (n:ℝ)^2)
  have j : 0 ≤ z := by unfold z;positivity
  by_contra! b
  have f (S : Finset (Sym2 V)) (e : Sym2 V) :
      #(active (family G n) S e) ≤ ⌊z⌋₊ := by
    induction e with
    | _ x y =>
      refine (root_cover _ _ _ _ _).trans ?_
      rcases (rooted G n x y).eq_empty_or_nonempty with a|⟨P,i⟩
      · simp [a]
      obtain ⟨_,_,l,c,d⟩ := mem_root.mp i
      exact Nat.le_floor ((le_div_iff₀' (by positivity)).mpr (b x y (l _ c _ d)))
  exact (necessary h p f).not_ge ((le_div_iff₀' (by positivity)).mp (Nat.floor_le j))
#print axioms root_cover
#print axioms crowded
end Bounds560.Local
