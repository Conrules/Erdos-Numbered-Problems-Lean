import ErdosGraph3.FiveAtlas

/-!
# Verification interface for the five-vertex inequalities

For a missing pair {u,v}, choose (u+v)/2 in Z/5Z as the first
vertex of the root triangle. Each ordered choice of a first vertex
and an endpoint occurs exactly once. The other two root positions
are filled in increasing order.

The checker needs only the colour symmetries, not any invariance of
the certificate under permutations of vertices. The final test only
uses the cached entries, each of which is independently verified.
-/

namespace Bounds811.Five
namespace Atlas
variable {m : ℕ} (D : Atlas m)

def ten (a b c d e f g h i j : C m) : ℤ :=
  D.entry f j i d b g e c h +
  D.entry e h j a d g c f i +
  D.entry g j d h a e i b f +
  D.entry h i c g a b j e f +
  D.entry b i g c a h f d j +
  D.entry a g h b c i d e j +
  D.entry c f e b a d i h j +
  D.entry b d f a c e g i j +
  D.entry d e a f b c j g h +
  D.entry a c b e d f h g i

def Valid (den : ℤ) : Prop :=
  (∀ a b c d e f, ∑ t, D.price a b c d e f t = 0) ∧
  (∀ a b c d e f g h i, D.entry a b c d e f g h i = D.score a b c d e f g h i) ∧
  (∀ a b c d e f g h i j, den * D.ten a b c d e f g h i j ≤ -(20 * scale))

def beginning (P : C m → C m → C m → C m → Bool) : Bool :=
  scan 0 fun a =>
  let k := bump 0 a
  scan k fun b =>
  let k := bump k b
  scan k fun c =>
  let k := bump k c
  scan k fun d =>
  P a b c d

def extent (a b c d : C m) := bump (bump (bump (bump 0 a) b) c) d

def margins (a b c d : C m) : Bool :=
  scan (extent a b c d) fun e =>
  let k := bump (extent a b c d) e
  scan k fun f =>
  addAll m (D.price a b c d e f) == 0

def entries (a b c d : C m) : Bool :=
  scan (extent a b c d) fun e =>
  let k := bump (extent a b c d) e
  scan k fun f =>
  let k := bump k f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  D.entry a b c d e f g h i == D.score a b c d e f g h i

def patterns (den : ℤ) (a b c d : C m) : Bool :=
  scan (extent a b c d) fun e =>
  let k := bump (extent a b c d) e
  scan k fun f =>
  let k := bump k f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  let k := bump k i
  scan k fun j =>
  decide (den * D.ten a b c d e f g h i j ≤ -(20 * scale))

theorem price_sum_perm (σ : Equiv.Perm (C m)) (a b c d e f : C m) :
    addAll m (D.price (σ a) (σ b) (σ c) (σ d) (σ e) (σ f)) =
    addAll m (D.price a b c d e f) := by
  rw [addAll_eq,addAll_eq]
  symm
  exact Fintype.sum_equiv σ _ _ fun t => (D.price_perm σ a b c d e f t).symm

theorem ten_perm (σ : Equiv.Perm (C m)) (a b c d e f g h i j : C m) :
    D.ten (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) (σ j) =
    D.ten a b c d e f g h i j := by
  simp only [ten,entry_perm]

theorem margins_ok (H : beginning (D.margins) = true)
    (a b c d e f : C m) : (∑ t, D.price a b c d e f t) = 0 := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,_⟩ := grow
  have fin : (addAll m (D.price (σ a) (σ b) (σ c) (σ d) (σ e) (σ f)) == 0) = true := by
    have ok := H
    have h0 := scan_ok ok g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    exact scan_ok h4 g5
  rw [D.price_sum_perm,addAll_eq,beq_iff_eq] at fin
  exact fin

theorem entries_ok (H : beginning (D.entries) = true)
    (a b c d e f g h i : C m) : 
    D.entry a b c d e f g h i = D.score a b c d e f g h i := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,_⟩ := grow
  have fin : (D.entry (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) == D.score (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i)) = true := by
    have ok := H
    have h0 := scan_ok ok g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    have h5 := scan_ok h4 g5
    have h6 := scan_ok h5 g6
    have h7 := scan_ok h6 g7
    exact scan_ok h7 g8
  rw [D.entry_perm,D.score_perm,beq_iff_eq] at fin
  exact fin

theorem patterns_ok (den : ℤ) (H : beginning (D.patterns den) = true)
    (a b c d e f g h i j : C m) : 
    den * D.ten a b c d e f g h i j ≤ -(20 * scale) := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i,j] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,_⟩ := grow
  have fin : (decide (den * D.ten (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) (σ j) ≤ -(20 * scale))) = true := by
    have ok := H
    have h0 := scan_ok ok g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    have h5 := scan_ok h4 g5
    have h6 := scan_ok h5 g6
    have h7 := scan_ok h6 g7
    have h8 := scan_ok h7 g8
    exact scan_ok h8 g9
  rw [decide_eq_true_eq,D.ten_perm] at fin
  exact fin

theorem verify {den : ℤ} (a : beginning D.margins = true)
    (b : beginning D.entries = true) (c : beginning (D.patterns den) = true) :
    D.Valid den := ⟨D.margins_ok a,D.entries_ok b,D.patterns_ok den c⟩

#print axioms verify
end Atlas
end Bounds811.Five
