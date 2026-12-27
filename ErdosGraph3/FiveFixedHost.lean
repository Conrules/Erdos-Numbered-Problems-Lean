import ErdosGraph3.FiveHosts

/-!
# Direct verification at a specified palette size

Here the row of a label outside the first six colours need not
vanish. The sum of all marginal prices has to be exactly zero.
This permits centred vector constructions at one palette size.
-/

namespace Bounds811.Five.Atlas
variable {m : ℕ} (D : Atlas m) (k : Host)

def fixedCost (a b c d e f g h i : C m) : ℤ :=
  2 * (addAll m fun t =>
    D.cached (D.rowId (key7 a b c d e f t)) (D.rowId (key7 a b c g h i t))) +
  D.price a b c d e f g + D.price a b c g h i d -
  2 * scale * k.mark a b c d e f g h i

def fixedPart (a b c d e : C m) : Bool :=
  let l := bump (extent a b c d) e
  scan l fun f =>
  let l := bump l f
  scan l fun g =>
  let l := bump l g
  scan l fun h =>
  let l := bump l h
  scan l fun i =>
  D.entry a b c d e f g h i == D.fixedCost k a b c d e f g h i

set_option maxHeartbeats 4000000 in
theorem fixed_ok (chk : batch5 (D.fixedPart k) = true) (a b c d e f g h i : C m) :
    D.entry a b c d e f g h i = D.cost k a b c d e f g h i := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,_⟩ := grow
  have fin : (D.entry (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) ==
      D.fixedCost k (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i)) = true := by
    unfold batch5 beginning fixedPart at chk
    have h0 := scan_ok chk g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    have h5 := scan_ok h4 g5
    have h6 := scan_ok h5 g6
    have h7 := scan_ok h6 g7
    exact scan_ok h7 g8
  have cost_eq : D.fixedCost k = D.cost k := by
    funext a b c d e f g h i
    simp only [fixedCost,cached,useNat_eq,cost,pair,vec]
  rw [D.entry_perm, cost_eq, D.cost_perm, beq_iff_eq] at fin
  exact fin

theorem fixed {den : ℤ} (margin : beginning D.margins = true)
    (entries : batch5 (D.fixedPart k) = true) (bound : batch6 (D.part6 den) = true) :
    D.Works k den := by
  refine ⟨fun a b c d e f => (D.margins_ok margin a b c d e f).symm.le,
    D.fixed_ok k entries,D.patterns_ok den ?_⟩
  rw [← D.quick_eq]
  exact bound

#print axioms fixed
end Bounds811.Five.Atlas
