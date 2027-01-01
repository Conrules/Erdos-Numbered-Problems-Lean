import ErdosGraph3.BurrTailMixed

/-!
# Two forest patterns with a two-edge extension

Both sides can have the exceptional vertex when the
core sizes agree. Removing a low-degree pivot gives
the mixed case. Otherwise both colours would lack
a clique with a two-neighbour extension.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


variable [Nonempty W]

theorem contradiction (g : Missing n G A B C S) (h : Missing n H L M Cᶜ S)
    (a : 5 ≤ #A) (o : #L = #A) (r : reserve n (#A+#L) ≤ #S)
    (l : R #A #L ≤ #S) : False := by
  by_cases p : Plenty C S (#A+#B)
  · by_cases q : Plenty Cᶜ S (#L+#M)
    · have b := h.thin q
      rw [o] at b l
      exact (g.thin p).both b a l
    have f : Missing n G A B (Cᶜ)ᶜ S := by rwa [compl_compl]
    exact step h f (by omega) o.symm (by rwa [add_comm #L]) (by rwa [o] at l ⊢) q
  exact step g h a o r l p

lemma Handle.limited (g : Handle G A B) (u : #A = n) (p : ¬Lands G (A ∪ B) C S) :
    Limited C S (2*n) := by
  intro T t c
  by_contra! h
  have a := g.small
  exact p (Lands.of_clique G t c ((card_union_le _ _).trans (by omega)))

theorem either (g : Handle G A B) (h : Handle H L M)
    (u : #A = n) (v : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ #S)
    (C : SimpleGraph W) : Lands G (A ∪ B) C S ∨ Lands H (L ∪ M) Cᶜ S := by
  by_contra t
  obtain ⟨a,b⟩ := not_or.mp t
  have w : Limited (Cᶜ)ᶜ S (2*n) := by rw [compl_compl]; exact g.limited u a
  exact contradiction (n := n) (G := G) (H := H) (C := C) (A := A) (B := B)
    (L := L) (M := M) (S := S) ⟨g,u.le,a,h.limited v b⟩ ⟨h,v.le,b,w⟩
    (by omega) (by omega) (by rw [u,v];exact (reserve_le p).trans r)
    (by rw [u,v];exact r)

#print axioms contradiction
#print axioms Handle.limited
#print axioms either
end Bounds545.Bridge
