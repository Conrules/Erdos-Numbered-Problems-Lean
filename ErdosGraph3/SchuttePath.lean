import ErdosGraph3.SchutteMass

/-!
# A tree of nested common predecessor sets

On each round choose an n-set U in the remaining pool, and then look up
a vertex pick U which beats U. The new pool consists of the vertices
beating pick U. The lookup is fixed once for all the rounds.
-/

noncomputable section
namespace Bounds902.Sample
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop} {n d : ℕ}

structure Selector (G : V → V → Prop) (n : ℕ) where
  pick : Finset V → V
  beats : ∀ U : Finset V, U.card = n → ∀ y ∈ U, G (pick U) y
  asymm : ∀ ⦃x y⦄, G x y → ¬ G y x

def selector (T : Good G n) (hn : 0 < n) : Selector G n := by
  classical
  have win : ∀ U : Finset V, ∃ x, U.card = n → ∀ y ∈ U, G x y := by
    intro U
    by_cases hu : U.card = n
    · obtain ⟨x,_,hx⟩ := T.wins U hu
      exact ⟨x,fun _ => hx⟩
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (hn.trans_le T.size)
      exact ⟨x,fun e => (hu e).elim⟩
  exact ⟨fun U => (win U).choose, fun U => (win U).choose_spec, T.asymm⟩

def child (G : V → V → Prop) (R : Finset V) (x : V) := R ∩ preds G {x}

@[simp] theorem mem_child {R : Finset V} {x y : V} :
    y ∈ child G R x ↔ y ∈ R ∧ G y x := by simp [child]

theorem child_sub (G : V → V → Prop) (R : Finset V) (x : V) : child G R x ⊆ R :=
  fun _ h => (mem_child.mp h).1

theorem child_eq (G : V → V → Prop) (S : Finset V) (x : V) :
    child G (preds G S) x = preds G (insert x S) := by ext; simp [and_comm]

theorem Selector.remainder (F : Selector G n) {R U : Finset V} (hu : U ∈ R.powersetCard n) :
    U ⊆ R \ child G R (F.pick U) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  intro y hy
  exact mem_sdiff.mpr ⟨sub hy, fun e => F.asymm (F.beats U sz y hy) (mem_child.mp e).2⟩

def Ready (G : V → V → Prop) (n : ℕ) : ℕ → Finset V → Prop
  | 0, _ => True
  | d+1, R => n ≤ R.card ∧ ∀ x, Ready G n d (child G R x)

theorem ready (T : Good G n) {S : Finset V} (len : S.card+d ≤ n) :
    Ready G n d (preds G S) := by
  induction d generalizing S with
  | zero => trivial
  | succ d ih =>
    have lt : S.card < n := by omega
    refine ⟨(Nat.le_succ n).trans (T.szekeres_base lt S rfl), ?_⟩
    intro x
    rw [child_eq]
    apply ih
    have small := card_insert_le x S
    omega

namespace Selector
variable (F : Selector G n) {R : Finset V}

def next (R U : Finset V) : Finset V := child G R (F.pick U)

def Paths : ℕ → Finset V → List (Finset V) → Prop
  | 0, _, us => us = []
  | _+1, _, [] => False
  | k+1, R, U::us => U ∈ R.powersetCard n ∧ Paths k (F.next R U) us

def expect : ℕ → Finset V → (List (Finset V) → ℝ) → ℝ
  | 0, _, f => f []
  | k+1, R, f => avg n R (fun U => expect k (F.next R U) (fun us => f (U::us)))

theorem exists_path (h : Ready G n d R) {f : List (Finset V) → ℝ} {a : ℝ}
    (small : F.expect d R f ≤ a) :
    ∃ us, F.Paths d R us ∧ f us ≤ a := by
  induction d generalizing R f with
  | zero => exact ⟨[],rfl,small⟩
  | succ d ih =>
    rw [Ready] at h
    rw [expect] at small
    obtain ⟨U,hU,he⟩ := select h.1 small
    obtain ⟨us,hu,hf⟩ := ih (h.2 (F.pick U)) he
    exact ⟨U::us,⟨hU,hu⟩,hf⟩

theorem expect_le (h : Ready G n d R) {f : List (Finset V) → ℝ} {a : ℝ}
    (ub : ∀ us, f us ≤ a) : F.expect d R f ≤ a := by
  induction d generalizing R f with
  | zero => exact ub []
  | succ d ih =>
    rw [Ready] at h
    rw [expect]
    exact avg_le h.1 fun U _ => ih (h.2 (F.pick U)) (fun us => ub (U::us))

theorem expect_mul (d : ℕ) (R : Finset V) (a : ℝ) (f : List (Finset V) → ℝ) :
    F.expect d R (fun us => a*f us) = a*F.expect d R f := by
  induction d generalizing R f with
  | zero => rfl
  | succ d ih =>
    rw [expect,expect]
    simp_rw [ih,avg_mul]

theorem expect_add (d : ℕ) (R : Finset V) (f g : List (Finset V) → ℝ) :
    F.expect d R (fun us => f us + g us) = F.expect d R f + F.expect d R g := by
  induction d generalizing R f g with
  | zero => rfl
  | succ d ih =>
    rw [expect,expect,expect]
    simp_rw [ih,avg_add]

/-- The extra sample from S can be placed at either end of the computation. -/
theorem swap (d : ℕ) (R S : Finset V) (f : Finset V → List (Finset V) → ℝ) :
    avg n S (fun U => F.expect d R (f U)) =
      F.expect d R (fun us => avg n S (fun U => f U us)) := by
  induction d generalizing R f with
  | zero => rfl
  | succ d ih =>
    simp only [expect]
    rw [avg_comm n S R]
    congr 1
    funext U
    exact ih (F.next R U) (fun W us => f W (U::us))

end Selector
end Bounds902.Sample
