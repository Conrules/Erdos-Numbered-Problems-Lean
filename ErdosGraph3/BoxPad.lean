import ErdosGraph3.BoxRule

/-!
# Adding free bits after reaching the target length
-/

namespace Bounds609.Box
variable {m n d k : ℕ}

def start (b : Bool) : ℤ := if b then 2 else 1

theorem start_range (b : Bool) : Inside 1 (start b) := by
  cases b <;> unfold Inside start <;> decide

theorem start_end (b : Bool) : End 1 (start b) := by
  cases b <;> unfold End start <;> decide

theorem start_inj : Function.Injective start := by
  intro b c h
  cases b <;> cases c <;> simp [start] at h ⊢

theorem Lift.succ (hn : 0 < n) (h : Lift n m d) : Lift n m (d+1) := by
  let p := fun i : Bool => if i then n else m
  let F := fun (s : ℤ) (b i : Bool) => if i then start b else s
  have he : Expansion m p F := by
    constructor
    · intro s hs b i
      cases i
      · exact hs
      · have hb := start_range b
        change Inside n (start b)
        unfold Inside at *
        omega
    · exact fun s hs _ => ⟨false,hs⟩
    · intro s t b c _ _ hl hu hd
      by_cases hst : s = t
      · have hbc := hd.resolve_left (not_not.mpr hst)
        refine ⟨true,?_⟩
        change Hit (start b) (start c)
        cases b <;> cases c <;> simp [start,Hit] at hbc ⊢
      · exact ⟨false,show Hit s t by unfold Hit; omega⟩
  let q := fun i : Bool => if i then 1 else d
  have hh (i : Bool) : Lift n (p i) (q i) := by
    cases i
    · exact h
    · exact leaf hn le_rfl
  have ht := assemble he (by simp) (by simp) hh
  simpa [Fintype.sum_bool,q,add_comm] using ht

theorem Lift.pad (hn : 0 < n) (h : Lift n m d) (hk : d ≤ k) : Lift n m k := by
  induction k,hk using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ hn

#print axioms Lift.pad
end Bounds609.Box
