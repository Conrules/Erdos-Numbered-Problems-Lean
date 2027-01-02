import ErdosGraph3.SplitRoleEvents

/-!
# A finite variational estimate for comparison trials

A large low-score event generates a probability supported on that
event. The relative entropy of this probability against the prior,
plus its expected adjustment, is strictly less than the local score
threshold plus the negative log mass budget. This does not require
a global lower bound on the density of the prior.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {X : Type} [Fintype X] {ν σ : Law X} {P : X → Prop}
  {g u : X → ℝ} {L A : ℝ}

def kl (σ ν : Law X) := ∑ x, σ x * log (σ x / ν x)

def allowed (σ ν : Law X) (P : X → Prop) :=
  ∀ x, 0 < σ x → 0 < ν x ∧ P x

def cost (σ ν : Law X) (u : X → ℝ) := kl σ ν + ∑ x, σ x * u x

def part (ν : Law X) (g : X → ℝ) (P : X → Prop) :=
  event (fun x => ν x * g x) P

def restrictedLaw (ν : Law X) (P : X → Prop) (hn : ∀ x, 0 ≤ g x)
    (mass : 0 < part ν g P) : Law X where
  prob x := (if P x then ν x * g x else 0) / part ν g P
  pos x := div_nonneg (by split; exact mul_nonneg (ν.pos x) (hn x); exact le_rfl) mass.le
  total := by rw [← sum_div]; exact div_self mass.ne'

theorem valid (hn : ∀ x, 0 ≤ g x) (mass : 0 < part ν g P)
    {x : X} (h : 0 < restrictedLaw ν P hn mass x) :
    P x ∧ 0 < g x ∧ 0 < ν x ∧
      log (restrictedLaw ν P hn mass x / ν x) = log (g x) - log (part ν g P) := by
  change 0 < (if P x then ν x*g x else 0)/part ν g P at h
  by_cases p : P x
  · rw [if_pos p] at h
    have m := (div_pos_iff_of_pos_right mass).mp h
    have i := pos_of_mul_pos_left m (hn x)
    have j := pos_of_mul_pos_right m (ν.pos x)
    refine ⟨p,j,i,?_⟩
    change log (((if P x then ν x*g x else 0)/part ν g P)/ν x) = _
    rw [if_pos p,← log_div j.ne' mass.ne']
    congr 1
    field_simp
  · simp [p] at h

theorem cost_lt (h : ∀ x, 0 < σ x → log (σ x / ν x) + u x < L) :
    cost σ ν u < L := by
  have pos : ∃ x, 0 < σ x := by
    by_contra! n
    have a := sum_nonpos (s := univ) (fun x _ => n x)
    rw [σ.total] at a
    norm_num at a
  obtain ⟨x,hx⟩ := pos
  rw [cost,kl,← sum_add_distrib]
  calc
    _ < ∑ x, σ x * L := by
      simp_rw [← mul_add]
      apply sum_lt_sum
      · intro y _
        rcases (σ.pos y).eq_or_lt with hy|hy
        · rw [← hy,zero_mul,zero_mul]
        exact (mul_lt_mul_of_pos_left (h y hy) hy).le
      exact ⟨x,mem_univ x,mul_lt_mul_of_pos_left (h x hx) hx⟩
    _ = L := by rw [← sum_mul,σ.total,one_mul]

theorem cheap (hn : ∀ x, 0 ≤ g x) (mass : exp (-A) ≤ part ν g P)
    (h : ∀ x, P x → 0 < g x → 0 < ν x → log (g x) + u x < L) :
    ∃ σ : Law X, allowed σ ν P ∧ cost σ ν u < L + A := by
  have m := (exp_pos _).trans_le mass
  have j := log_le_log (exp_pos _) mass
  rw [log_exp] at j
  refine ⟨restrictedLaw ν P hn m,fun x hx => ?_,cost_lt ?_⟩
  · have a := valid hn m hx
    exact ⟨a.2.2.1,a.1⟩
  intro x hx
  obtain ⟨a,b,c,d⟩ := valid hn m hx
  rw [d]
  linarith only [j,h x a b c]

#print axioms valid
#print axioms cheap
end Bounds562.Role
