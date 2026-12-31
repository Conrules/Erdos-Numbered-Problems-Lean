import ErdosGraph3.RamseyMeshCover

/-!
# A one-sided comparison at multiples of three

For each fixed number of iterations the cumulative loss can be made
as small as desired. No rate of decay or summability is used.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

variable {f : ℕ → ℝ}

def NoDrop (f : ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, f n ≤ f (3*n) + ε

def Dyadic (f : ℕ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun k : ℕ => f (2^k)) atTop (𝓝 r)

lemma multiple (p : 0 < a) : Tendsto (fun n : ℕ => a*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n p) tendsto_id

lemma NoDrop.iterate (h : NoDrop f) (k : ℕ) (p : 0 < ε) :
    ∀ᶠ n in atTop, f n ≤ f (3^k*n) + ε := by
  induction k generalizing ε with
  | zero => filter_upwards with n;simpa using p.le
  | succ k ih =>
    filter_upwards [ih (half_pos p),(multiple (by positivity : 0 < (3:ℕ)^k)).eventually
      (h _ (half_pos p))] with n i j
    rw [pow_succ',mul_assoc]
    linarith only [i,j]

lemma NoDrop.uniform (h : NoDrop f) (J : ℕ) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j ≤ J, f n ≤ f (3^j*n) + ε := by
  induction J with
  | zero =>
    filter_upwards [h.iterate 0 p] with n i
    exact fun j g => by rwa [show j = 0 by omega]
  | succ J ih =>
    filter_upwards [ih,h.iterate (J+1) p] with n i l
    intro j a
    rcases a.eq_or_lt with e|e
    · rwa [e]
    exact i j (by omega)

lemma necessary (t : Tendsto f atTop (𝓝 r)) : Dyadic f r ∧ NoDrop f := by
  refine ⟨t.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))),?_⟩
  intro ε p
  have q := t.sub (t.comp (multiple (by decide : 0 < (3:ℕ))))
  rw [sub_self] at q
  filter_upwards [q.eventually (gt_mem_nhds p)] with n i
  exact (sub_le_iff_le_add'.mp i.le)
#print axioms NoDrop.iterate
#print axioms NoDrop.uniform
#print axioms necessary
end RamseyGaps.Mesh
