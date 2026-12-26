import ErdosGraph3.TriangleSignals

/-!
# A checked split order for four independent sets

Each internal node consumes six bits encoding a vertex. Child
states and contradictions are recomputed. The value 0 signals
failure. Unused colours share a branch by symmetry.
-/

namespace Bounds1013.Check

abbrev Task := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def attempt (g : ℕ → ℕ) (next : Task) (v : ℕ) (skip : Bool)
    (a b c d tape : ℕ) : ℕ :=
  if tape == 0 then 0
  else if skip || a.testBit v then tape
  else next (a ||| g v) b c d tape

def branch (g : ℕ → ℕ) (m : ℕ) (next : Task) (a b c d tape : ℕ) : ℕ :=
  if ((m &&& a &&& b &&& c &&& d) != 0 ||
      ((31 &&& a &&& b &&& c &&& d) != 0 && stop a b c d != 0)) then tape else
  let v := tape % 64
  if m.testBit v then
    let t := attempt g next v false a b c d (tape / 64)
    let u := attempt g next v (a == 0 && b == 0) b a c d t
    let w := attempt g next v (b == 0 && c == 0) c a b d u
    attempt g next v (c == 0 && d == 0) d a b c w
  else 0

def check (g : ℕ → ℕ) (m : ℕ) : ℕ → Task :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ next => branch g m next)

def Sound (g : ℕ → ℕ) (m : ℕ) (next : Task) : Prop :=
  ∀ {a b c d t}, next a b c d t ≠ 0 → ¬ Four g m a b c d

variable {g : ℕ → ℕ} {m a b c d t v : ℕ} {s : Bool} {next : Task}

theorem attempt_sound (ok : Sound g m next) (h : attempt g next v s a b c d t ≠ 0) :
    t ≠ 0 ∧ (s = false → ¬ First g m v a b c d) := by
  by_cases ht : t = 0
  · simp [attempt, ht] at h
  refine ⟨ht,?_⟩
  rintro rfl hf
  obtain ⟨he,hf'⟩ := hf.step
  simp only [attempt,beq_iff_eq,ht,he,Bool.or_self,Bool.false_eq_true,if_false] at h
  exact ok h hf'

theorem branch_sound (ok : Sound g m next) : Sound g m (branch g m next) := by
  intro a b c d t h hf
  let v := t % 64
  obtain ⟨h0,h1⟩ := hf.empty
  simp only [branch,h0,h1,bne_self_eq_false,Bool.and_false,Bool.or_self,Bool.false_eq_true,if_false] at h
  by_cases hv : m.testBit (t % 64)
  · rw [if_pos hv] at h
    obtain ⟨h3,hd⟩ := attempt_sound ok h
    obtain ⟨h2,hc⟩ := attempt_sound ok h3
    obtain ⟨h1,hb⟩ := attempt_sound ok h2
    have ha := (attempt_sound ok h1).2 rfl
    have fb : ¬ First g m v b a c d := by
      by_cases e : a = b
      · subst b; exact ha
      exact hb (by simp; grind)
    have fc : ¬ First g m v c a b d := by
      by_cases e : b = c
      · subst c; exact fb
      exact hc (by simp; grind)
    have fd : ¬ First g m v d a b c := by
      by_cases e : c = d
      · subst d; exact fc
      exact hd (by simp; grind)
    rcases hf.split hv with he|he|he|he
    · exact ha he
    · exact fb he
    · exact fc he
    · exact fd he
  · simp [hv] at h

theorem sound (fuel : ℕ) : Sound g m (check g m fuel) := by
  induction fuel with
  | zero => exact fun h => False.elim (h rfl)
  | succ _ ih => exact branch_sound ih

def rejects (g : ℕ → ℕ) (m tape : ℕ) : Bool :=
  check g m 32 0 0 0 0 tape != 0

theorem rejects_sound (h : rejects g m t = true) : ¬ Four g m 0 0 0 0 := by
  exact sound 32 (t := t) (bne_iff_ne.mp h)

#print axioms rejects_sound
end Bounds1013.Check
