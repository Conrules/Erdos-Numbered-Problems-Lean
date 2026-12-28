import ErdosGraph3.CubeDegree

/-!
# A local form of the upper bound on a coordinate face

Fix an arbitrary set of axes J and the bits outside it. A separate
coefficient array may be used for every choice of the exterior bits.
We track the mean directional bias under this conditioning. The
same-side symmetry condition is inherited by faces.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V} {a f : Rules V} {d : ℕ}

def pin (J : Finset V) (f : Rules V) (x : Finset V) : Rules V :=
  fun i y => f i (paste J y x)

def Fits (d : ℕ) (J : Finset V) (f : Rules V) : Prop :=
  ∀ x, ∃ a : Rules V, Level d J a ∧ ∀ i ∈ J, pin J f x i = eval J a i

theorem Level.freeze (h : Level d I a) (u : J ⊆ I) (x : Finset V) :
    Level d J (face I J x a) := by
  intro i hi b hb c hc e s hs ni nb nc t
  unfold face Bounds86.freeze
  apply sum_congr rfl
  intro r hr
  rw [insert_union,insert_union]
  have v := mem_powerset.mp hr
  have g := (exterior_disjoint I J x).mono_right v
  exact h i (u hi) b (u hb) c (u hc) e (s ∪ r)
    (union_subset (hs.trans u) (v.trans (exterior_sub I J x)))
    (by simp [ni,disjoint_left.mp g hi]) (by simp [nb,disjoint_left.mp g hb])
    (by simp [nc,disjoint_left.mp g hc])
    (t.trans (card_le_card subset_union_left))

theorem Level.fits (h : Level d I a) (u : J ⊆ I) : Fits d J (eval I a) :=
  fun x => ⟨face I J x a,h.freeze u x,fun _ hi =>
    funext fun y => (eval_face u a hi x y).symm⟩

theorem square_copy {g : Rules V} (q : SquareFree J f) (e : ∀ i ∈ J, f i = g i) :
    SquareFree J g := by
  intro i hi j hj t x ni nj
  rw [← e i hi,← e j hj]
  exact q i hi j hj t x ni nj

variable [Fintype V]

theorem bias_pin (J : Finset V) (f : Rules V) (i : V) :
    (uniform V).E (fun x => bias (pin J f x) i) = bias f i :=
  resample J (fun x => sign (f i x))

theorem pin_total (J : Finset V) (f : Rules V) :
    (uniform V).E (fun x => ∑ i ∈ J, bias (pin J f x) i) = ∑ i ∈ J, bias f i := by
  rw [mean_sum J (fun i x => bias (pin J f x) i)]
  simp only [bias_pin]

theorem good_face_bound {N : ℕ} (pn : 0 < N) (l : N * limit d N ≤ J.card)
    (h : Fits d J f) (x : Finset V) (q : SquareFree J (pin J f x)) :
    (N : ℝ) * (∑ i ∈ J, bias (pin J f x) i) ≤ 8 * J.card := by
  obtain ⟨b,t,e⟩ := h x
  have z := level_mass pn t (square_copy q e)
  have c : (N : ℝ) * limit d N ≤ J.card := by exact_mod_cast l
  have w (i : V) (hi : i ∈ J) : bias (pin J f x) i = bias (eval J b) i := by
    unfold bias
    rw [e i hi]
  rw [sum_congr rfl w]
  linarith only [z,c]

#print axioms Level.fits
#print axioms pin_total
#print axioms good_face_bound
end Bounds86
