import ErdosGraph3.FiveHosts

/-!
# A finite test with a variable lower bound on the palette

A label not appearing on a given K4 receives the zero vector. Its
price is nonnegative. We evaluate a reference sum on ten labels
and charge for the difference between ten and the specified palette
threshold. Every additional label will improve or preserve the sum.

All assignments tested here use at most ten labels. The third check,
on ten edge positions, is the same one used for the K4 estimates.
-/

namespace Bounds811.Five.Atlas

variable (D : Atlas 10) (lo : ℕ) (k : Host)

def clean (a b c d e f t : C 10) : Prop :=
  t ∉ [a,b,c,d,e,f] →
    D.vec a b c d e f t = D.rows 0 ∧ 0 ≤ D.price a b c d e f t ∧
    0 ≤ addAll 10 (D.price a b c d e f) + ((lo:ℤ)-10)*D.price a b c d e f t

instance cleanDec (a b c d e f t : C 10) : Decidable (D.clean lo a b c d e f t) := by
  unfold clean
  infer_instance

def freshTest (a b c d : C 10) : Bool :=
  scan (extent a b c d) fun e =>
  let l := bump (extent a b c d) e
  scan l fun f =>
  let l := bump l f
  scan l fun t => decide (D.clean lo a b c d e f t)

def cachedCost (a b c d e f g h i : C 10) : ℤ :=
  2 * (addAll 10 fun t =>
    D.cached (D.rowId (key7 a b c d e f t)) (D.rowId (key7 a b c g h i t))) +
  D.price a b c d e f g + D.price a b c g h i d -
  2 * scale * k.mark a b c d e f g h i

def hostPart (a b c d e : C 10) : Bool :=
  let l := bump (extent a b c d) e
  scan l fun f =>
  let l := bump l f
  scan l fun g =>
  let l := bump l g
  scan l fun h =>
  let l := bump l h
  scan l fun i =>
  D.entry a b c d e f g h i == D.cachedCost k a b c d e f g h i

theorem fresh_ok (h : beginning (D.freshTest lo) = true) (a b c d e f t : C 10) :
    D.clean lo a b c d e f t := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,t] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,_⟩ := grow
  have w : decide (D.clean lo (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ t)) = true := by
    have h0 := scan_ok h g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    have h5 := scan_ok h4 g5
    exact scan_ok h5 g6
  rw [decide_eq_true_eq, clean, D.vec_perm, D.price_perm, D.price_sum_perm] at w
  simpa only [clean, List.mem_cons,List.not_mem_nil,EmbeddingLike.apply_eq_iff_eq] using w

set_option maxHeartbeats 4000000 in
theorem host_ok (chk : batch5 (D.hostPart k) = true) (a b c d e f g h i : C 10) :
    D.entry a b c d e f g h i = D.cost k a b c d e f g h i := by
  obtain ⟨σ,grow⟩ := arrange [a,b,c,d,e,f,g,h,i] 0
  simp only [List.map_cons,List.map_nil,GrowsAt] at grow
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,_⟩ := grow
  have fin : (D.entry (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i) ==
      D.cachedCost k (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) (σ g) (σ h) (σ i)) = true := by
    unfold batch5 beginning hostPart at chk
    have h0 := scan_ok chk g0
    have h1 := scan_ok h0 g1
    have h2 := scan_ok h1 g2
    have h3 := scan_ok h2 g3
    have h4 := scan_ok h3 g4
    have h5 := scan_ok h4 g5
    have h6 := scan_ok h5 g6
    have h7 := scan_ok h6 g7
    exact scan_ok h7 g8
  have cost_eq : D.cachedCost k = D.cost k := by
    funext a b c d e f g h i
    simp only [cachedCost,cached,useNat_eq,cost,pair,vec]
  rw [D.entry_perm, cost_eq, D.cost_perm, beq_iff_eq] at fin
  exact fin

structure Checked (den : ℤ) : Prop where
  zero : Pack.dot (D.rows 0) (D.rows 0) = 0
  fresh : ∀ a b c d e f t, D.clean lo a b c d e f t
  value : ∀ a b c d e f g h i, D.entry a b c d e f g h i = D.cost k a b c d e f g h i
  all : ∀ a b c d e f g h i j, den * D.ten a b c d e f g h i j ≤ -(20 * scale)

theorem checked {den : ℤ} (zero : Pack.dot (D.rows 0) (D.rows 0) = 0)
    (fresh : beginning (D.freshTest lo) = true) (entries : batch5 (D.hostPart k) = true)
    (bound : batch6 (D.part6 den) = true) : D.Checked lo k den := by
  refine ⟨zero, D.fresh_ok lo fresh, D.host_ok k entries, D.patterns_ok den ?_⟩
  rw [← D.quick_eq]
  exact bound

#print axioms checked
end Bounds811.Five.Atlas
