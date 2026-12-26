import ErdosGraph3.SchutteLift
import ErdosGraph3.Cyclic

/-!
# Certifying lower bounds on Schütte's function by a table of level bounds

An input table lists proposed lower bounds for the common predecessors of
s vertices, starting at s=0. The kernel checks every integer between the
doubling bound and the claimed improvement. No monotonicity of the local
test in the size of a predecessor set is assumed.
-/

namespace Bounds902
open Bounds112 (allLess less_sound)
open Finset
namespace Scheme

def entry (n : ℕ) (xs : List ℕ) (i : ℕ) : ℕ :=
  if n < i then 0 else xs[i]?.getD 0

def known (s : ℕ) (L : ℕ → ℕ) (j : ℕ) : ℕ :=
  if s < j then L j else 0

/-- d steps of the local extension count, producing the bound for j-sets. -/
def iterate (s m : ℕ) (L : ℕ → ℕ) : ℕ → ℕ → ℕ × Bool := Nat.rec
  (fun j => (known s L j, false))
  (fun _ prev j =>
    match prev (j+1) with
    | (l, flag) => liftRow m (L (s+1)) j (known s L j) (L (s+j)) (l,flag))

def rejects (n N s m : ℕ) (L : ℕ → ℕ) : Bool :=
  let l := (iterate s m L (n-1) 1).1
  decide (2*((N-s-m)*(m-L (s+1))) + m*(m-1) < 2*(m*l))

def row (n N s : ℕ) (L : ℕ → ℕ) : Bool :=
  let a := 2*L (s+1)+1
  allLess (L s-a) (fun i => rejects n N s (a+i) L)

/-- N is the largest order being excluded. -/
def check (n N : ℕ) (xs : List ℕ) : Bool :=
  let L := entry n xs
  decide (L n ≤ 1) && decide (L (n-1) ≤ n+1) &&
    allLess (n-1) (fun s => row n N s L) && decide (N < L 0)

variable {V : Type*} [Fintype V] {G : V → V → Prop}
  {n N s : ℕ} {A R : Finset V} {L : ℕ → ℕ}

private theorem use_known (later : ∀ i, s < i → Level G i (L i)) (j : ℕ) :
    Level G j (known s L j) := by
  unfold known
  split
  · next h => exact later j h
  · exact fun _ _ => Nat.zero_le _

theorem iterate_correct (T : Tournament G) (hs : A.card = s) (hr : R = preds G A)
    (later : ∀ i, s < i → Level G i (L i)) (d j : ℕ) (pos : 0 < j) :
    let u := iterate s R.card L d j
    Strong G R j u.1 u.2 := by
  induction d generalizing j with
  | zero =>
    exact ⟨fun U _ he => use_known later j U he, by simp [iterate]⟩
  | succ d ih =>
    have hp := ih (j+1) (by omega)
    have next := later (s+1) (by omega)
    have inside := later (s+j) (by omega)
    have glob := use_known later j
    generalize e : iterate s R.card L d (j+1) = st at hp
    obtain ⟨l,flag⟩ := st
    have ans := T.liftRow_sound hs hr next pos inside glob (state := (l,flag)) hp
    simp only [iterate] at e ⊢
    rw [e]
    exact ans

theorem row_correct (T : Good G n) (cap : Fintype.card V ≤ N)
    (hs : s < n-1) (later : ∀ i, s < i → Level G i (L i))
    (pass : row n N s L = true) : Level G s (L s) := by
  intro A ha
  let R := preds G A
  have next := later (s+1) (by omega)
  have low : 2*L (s+1)+1 ≤ R.card := T.double (by omega) next A ha
  by_contra! lt
  change R.card < L s at lt
  let a := 2*L (s+1)+1
  have bound : R.card-a < L s-a := by unfold a; omega
  have failed := less_sound pass bound
  rw [Nat.add_sub_of_le low] at failed
  have loc := iterate_correct T.toTournament ha (show R = preds G A from rfl) later (n-1) 1
    (Nat.zero_lt_succ 0)
  have count := T.finish ha (show R = preds G A from rfl) next loc.1
  have up := Nat.sub_le_sub_right (Nat.sub_le_sub_right cap s) R.card
  have big := count.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right (R.card-L (s+1)) up)) _)
  exact (Nat.not_lt.mpr big) (of_decide_eq_true failed)

theorem sound {xs : List ℕ} (pass : check n N xs = true)
    (T : Good G n) (cap : Fintype.card V ≤ N) : False := by
  let L := entry n xs
  change (decide (L n ≤ 1) && decide (L (n-1) ≤ n+1) &&
    allLess (n-1) (fun s => row n N s L) && decide (N < L 0)) = true at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨hn,h1⟩,rows⟩,final⟩ := pass
  have lower : ∀ d s : ℕ, n ≤ s+d → Level G s (L s) := by
    intro d
    induction d with
    | zero =>
      intro s he
      by_cases hgt : n < s
      · simp [L,entry,hgt,Level]
      have se : s = n := by omega
      subst s
      exact fun U hu => hn.trans (T.one le_rfl U hu)
    | succ d ih =>
      intro s he
      by_cases ge : n ≤ s+d
      · exact ih s ge
      by_cases hlt : s < n-1
      · exact row_correct T cap hlt (fun i hi => ih i (by omega)) (less_sound rows hlt)
      have se : s = n-1 := by omega
      have sm : s < n := by omega
      rw [← se] at h1
      exact fun U hu => h1.trans (T.szekeres_base sm U hu)
  exact (Nat.not_lt.mpr ((lower n 0 (by omega)).zero.trans cap)) final

theorem lower {n N : ℕ} {xs : List ℕ} (pass : check n N xs = true) : N+1 ≤ f n := by
  obtain ⟨G, T⟩ := realizes n
  by_contra! h
  exact sound pass T (by rw [Fintype.card_fin]; omega)

#print axioms lower
end Scheme
end Bounds902
