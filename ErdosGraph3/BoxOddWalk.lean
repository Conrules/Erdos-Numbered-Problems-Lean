import ErdosGraph3.OddQuadratic
import ErdosGraph3.BoxMarch

/-!
# Odd closed walks and codes in products of cycles

No assumption on chordlessness or injectivity is needed.
An odd closed walk in any pullback of a cycle has nonzero
winding displacement, of absolute value at least its period.
-/

namespace Bounds609.Box
open SimpleGraph
variable {n k : ℕ} {V : Type*}

def Neighbours (n : ℕ) (x y : ℤ) : Prop :=
  ∃ q : ℤ, x - y = (2*(n:ℤ)+1)*q + 1 ∨ x - y = (2*(n:ℤ)+1)*q - 1

theorem Neighbours.symm {x y : ℤ} (h : Neighbours n x y) : Neighbours n y x := by
  obtain ⟨q,h⟩ := h
  refine ⟨-q,?_⟩
  rw [mul_neg]
  omega

theorem Hit.wrap {x y : ℤ} (h : Hit x y) (n : ℕ) : Neighbours n x y := by
  unfold Hit at h
  exact ⟨0,by rw [mul_zero]; omega⟩

theorem displacement {G : SimpleGraph V} (L : V → ℤ)
    (h : ∀ x y, G.Adj x y → Neighbours n (L x) (L y))
    {x y : V} (w : G.Walk x y) :
    ∃ q z : ℤ, L x - L y = (2*(n:ℤ)+1)*q + z ∧
      - (w.length:ℤ) ≤ z ∧ z ≤ w.length ∧ z%2 = (w.length:ℤ)%2 := by
  induction w with
  | nil => exact ⟨0,0,by simp⟩
  | @cons x y z hxy w ih =>
    obtain ⟨q,d,he,hl,hu,hp⟩ := ih
    obtain ⟨j,hj⟩ := h x y hxy
    rw [Walk.length_cons]
    rcases hj with hj|hj
    · exact ⟨j+q,d+1,by rw [mul_add]; omega⟩
    · exact ⟨j+q,d-1,by rw [mul_add]; omega⟩

theorem odd_length {G : SimpleGraph V} (L : V → ℤ)
    (h : ∀ x y, G.Adj x y → Neighbours n (L x) (L y))
    {x : V} (w : G.Walk x x) (ho : Odd w.length) : 2*n+1 ≤ w.length := by
  obtain ⟨q,z,he,hl,hu,hp⟩ := displacement L h w
  obtain ⟨j,hj⟩ := ho
  have hn : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    omega
  have hpos : 0 ≤ 2*(n:ℤ)+1 := by omega
  rcases lt_or_gt_of_ne hn with ht|ht
  · have := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) hpos
    linarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hpos
    linarith

def Code (n k : ℕ) (L : V → Fin k → ℤ) := ∀ x y : V, x ≠ y →
  ∃ i, Neighbours n (L x i) (L y i)

theorem Code.colouring (hk : 0 < k) {L : V → Fin k → ℤ} (h : Code n k L) :
    ∃ c : Sym2 V → Fin k, ∀ (i : Fin k) x, ∀ w : (colourPart c i).Walk x x,
      Odd w.length → 2*n+1 ≤ w.length := by
  classical
  let R (i : Fin k) : Sym2 V → Prop := Sym2.lift
    ⟨fun x y => x ≠ y → Neighbours n (L x i) (L y i),fun x y => by
      apply propext
      exact ⟨fun h hn => (h (Ne.symm hn)).symm,fun h hn => (h (Ne.symm hn)).symm⟩⟩
  have hr (e : Sym2 V) : ∃ i, R i e := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_cases hn : x = y
      · exact ⟨⟨0,hk⟩,fun h => (h hn).elim⟩
      obtain ⟨i,hi⟩ := h x y hn
      exact ⟨i,fun _ => hi⟩
  choose c hc using hr
  refine ⟨c,fun i x w => odd_length (fun y => L y i) ?_ w⟩
  intro y z hyz
  obtain ⟨hn,hl|hl⟩ := hyz
  · exact hl ▸ (show Neighbours n (L y (c s(y,z))) (L z (c s(y,z))) from hc s(y,z) hn)
  · exact hl ▸ (show Neighbours n (L z (c s(z,y))) (L y (c s(z,y))) from
      hc s(z,y) (Ne.symm hn)).symm

#print axioms Code.colouring
end Bounds609.Box
