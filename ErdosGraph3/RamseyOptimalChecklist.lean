import ErdosGraph3.RamseyOptimalNormalize

/-!
# The finite certificate for the optimal common threshold

Each of the three pairs of masks specifies a rule for edge
size m, selected by m modulo four. A saturated record can stand
for arbitrarily large trees, so its test is run regardless of
the lower bound on m. We test all possible outer parameters
with j at least two and i+j at most h+2.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

variable {M : Masks}

variable {w₀ : Tag} {D : ℕ}

def masks (m : ℕ) : Masks :=
  match m%4 with
  | 1 => ⟨0x471c001ce00078c4021c200,0x924980000000924980924980820880104180⟩
  | 3 => ⟨0x471c0046a00043840046200,0x924980000000924980924980820880104180⟩
  | _ => ⟨0x238c40041f80046200,0x924980000080924980000080924980104080⟩

lemma periodic (h : m%4 = n%4) : masks m = masks n := by
  unfold masks
  rw [h]

def Eligible (m : ℕ) := 12 ≤ m ∧ m ≠ 13

instance (m : ℕ) : Decidable (Eligible m) := by
  unfold Eligible
  infer_instance

def opposite (h : ℕ) := decide (h = 2)

def directPass (s : Tag) (h : ℕ) : Bool :=
  let m := s.total-h
  if (Eligible m ∨ Saturated s) ∧ h ≤ s.grade ∧ (h+2 < s.l+s.p ∨ s.b = 0)
  then directTest (masks m) (opposite h) h s
  else true

def insidePass (s : Tag) (h i j : ℕ) : Bool :=
  let m := i+j+s.total-h
  if Eligible m ∨ Saturated s then insideTest (masks m) (opposite h) h i j s
  else true

def trial (s : Tag) (h : ℕ) :=
  directPass s h &&
    (List.range (h+1)).all fun i =>
      (List.range (h+1-i)).all fun j => insidePass s h i (j+2)

def row (l : ℕ) :=
  (List.range 8).all fun i =>
    let p := i+2
    (List.range 10).all fun d =>
      let q := p+d
      (List.range (cap q+1)).all fun b =>
        let s : Tag := ⟨l,p,q,b⟩
        trial s 1 && trial s 2

lemma row_case (v : s.ok) (w : Box s) (x : row s.l) (a : 1 ≤ h) (b : h ≤ 2) :
    trial s h := by
  obtain ⟨y,z,f⟩ := v
  obtain ⟨_,l,g⟩ := w
  simp only [row,List.all_eq_true,List.mem_range,Bool.and_eq_true] at x
  specialize x (s.p-2) (by omega) (s.q-s.p) g
  rw [show s.p-2+2 = s.p by omega,show s.p+(s.q-s.p) = s.q by omega] at x
  have t := x s.b (by omega)
  rcases show h = 1 ∨ h = 2 by omega with rfl|rfl
  · exact t.1
  exact t.2

lemma trial_inside (v : trial s h) (g : 2 ≤ j) (w : i+j ≤ h+2) :
    insidePass s h i j := by
  simp only [trial,Bool.and_eq_true,List.all_eq_true,List.mem_range] at v
  simpa only [show j-2+2 = j by omega] using v.2 i (by omega) (j-2) (by omega)

#print axioms row_case
#print axioms trial_inside
end Bounds562.Step.Optimal
