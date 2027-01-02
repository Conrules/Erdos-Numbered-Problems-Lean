import ErdosGraph3.StarCubicLow
import ErdosGraph3.StarCubicThirty
import ErdosGraph3.StarRowsRange

/-!
# Exact value at 39 leaves and the offset-three range

For even m≥6, only m=28 remains outside this argument.
The case m=6 gives R(C₄,K_{1,39})=46 by combining a
q=7 construction with a spectral upper bound. Compare
the candidate proof with computational certificates in
github.com/zach7036/c4-star-ramsey. Our proof does not use
the certificates or an enumeration of graphs.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

theorem no_frame_except (h : Frame G m) (ev : Even m) (l : 6 ≤ m)
    (ne : m ≠ 28) : False := by
  by_cases r : 30 ≤ m
  · exact no_frame30 h ev r
  apply lower_range h ev l
  obtain ⟨k,t⟩ := ev
  omega

theorem no_graph_except (ev : Even m) (l : 6 ≤ m) (ne : m ≠ 28)
    (sz : Fintype.card V = m^2+m+4) (g : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have h : Near G m 3 := regular g (by rw [sz];ring) (by omega) f
  obtain ⟨w⟩ := frame h ev (by omega)
  exact no_frame_except w ev l ne

theorem star_except (ev : Even m) (l : 6 ≤ m) (ne : m ≠ 28) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) fun _ g f =>
    no_graph_except ev l ne (Fintype.card_fin _) g f

theorem degree_except (ev : Even m) (l : 6 ≤ m) (ne : m ≠ 28) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper fun _ g f => no_graph_except ev l ne (Fintype.card_fin _) g f

theorem no_46 (g : SimpleGraph (Fin 46)) (i : ∀ x, 7 ≤ g.degree x) :
    cycleGraph 4 ⊑ g := by
  by_contra w
  exact no_graph_except (m := 6) (by decide) le_rfl (by decide)
    (Fintype.card_fin 46) (thin_of_no_cycle w) i

lemma seven : IsPrimePow 7 :=
  (isPrimePow_nat_iff _).mpr ⟨7,1,by decide,by decide,rfl⟩

theorem value_39 : ramsey 39 = 46 :=
  le_antisymm (star_except (m := 6) (by decide) le_rfl (by decide))
    (Rows.lower (d := 6) seven (by decide) (by decide) (by decide))

theorem degree_46 : force4 46 = 7 :=
  le_antisymm (degree_except (m := 6) (by decide) le_rfl (by decide))
    (Rows.threshold (d := 6) seven (by decide) (by decide) (by decide) (by decide))
#print axioms star_except
#print axioms degree_except
#print axioms no_46
#print axioms value_39
#print axioms degree_46
end Bounds552.Cubic
