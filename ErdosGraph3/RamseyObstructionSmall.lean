import ErdosGraph3.RamseyObstructionClause

/-!
# Obstructions for input uniformities five and six

At a common input target of seven, no rule on the ordered
non-caterpillar shapes can satisfy both certificates. There
are five witness hosts at uniformity six and fifteen at five.
The minor lists and the Boolean implications are checked here.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

def back : ℕ → Shape
  | 0 => tip
  | n+1 => join (back n) tip

def forth : ℕ → Shape
  | 0 => tip
  | n+1 => join tip (forth n)

set_option maxHeartbeats 6000000 in
theorem barrier6 (l : Cert (by_shape f) 6 8 1 true)
    (s : Cert (by_shape f) 6 9 2 false) : False := by
  have w1 := clause l (join (back 5) (back 1))
    [(join (back 4) (back 1))] (by decide +kernel)
  have w2 := clause l (join (back 1) (forth 5))
    [(join (back 1) (forth 4))] (by decide +kernel)
  have w3 := clause s (join (back 2) (forth 5))
    [(join (back 1) (forth 4)),
     (join (back 2) (forth 3))] (by decide +kernel)
  have w4 := clause l (join (back 3) (forth 3))
    [(join (back 2) (forth 3)),
     (join (back 3) (forth 2))] (by decide +kernel)
  have w5 := clause s (join (back 5) (forth 2))
    [(join (back 3) (forth 2)),
     (join (back 4) (back 1))] (by decide +kernel)
  clear l s
  simp only [Hit,or_false] at *
  grind

set_option maxHeartbeats 6000000 in
theorem barrier5 (l : Cert (by_shape f) 5 8 1 true)
    (s : Cert (by_shape f) 5 9 2 false) : False := by
  have w1 := clause l (join (back 1) (forth 5))
    [(join (back 1) (forth 3))] (by decide +kernel)
  have w2 := clause l (join (back 5) (back 1))
    [(join (back 3) (back 1))] (by decide +kernel)
  have w3 := clause l (join (join (join (join (join (back 1) (back 1)) tip) tip) tip) tip)
    [(join (join (join (back 1) (back 1)) tip) tip)] (by decide +kernel)
  have w4 := clause l (join (forth 5) (back 1))
    [(join (forth 3) (back 1))] (by decide +kernel)
  have w5 := clause l (join tip (join tip (join tip (join tip (join (back 1) (back 1))))))
    [(join tip (join tip (join (back 1) (back 1))))] (by decide +kernel)
  have w6 := clause s (join (back 2) (forth 5))
    [(join (back 1) (forth 3)),
     (join (back 2) (forth 2))] (by decide +kernel)
  have w7 := clause s (join (forth 5) (back 2))
    [(join (forth 2) (back 2)),
     (join (forth 3) (back 1))] (by decide +kernel)
  have w8 := clause s (join (forth 2) (forth 5))
    [(join (back 1) (forth 3)),
     (join (forth 2) (forth 2))] (by decide +kernel)
  have w9 := clause s (join (back 5) (back 2))
    [(join (back 2) (back 2)),
     (join (back 3) (back 1))] (by decide +kernel)
  have w10 := clause s (join (join (join (join (join (back 1) (back 1)) tip) tip) tip) (back 1))
    [(join (back 3) (back 1)),
     (join (join (back 1) (back 1)) (back 1)),
     (join (join (forth 2) tip) (back 1)),
     (join (join (join (back 1) (back 1)) tip) tip)] (by decide +kernel)
  have w11 := clause s (join (back 1) (join tip (join tip (join tip (join (back 1) (back 1))))))
    [(join (back 1) (forth 3)),
     (join (back 1) (join (back 1) (back 1))),
     (join (back 1) (join tip (back 2))),
     (join tip (join tip (join (back 1) (back 1))))] (by decide +kernel)
  have w12 := clause l (join (join (forth 2) tip) (join (back 1) (back 1)))
    [(join (back 1) (join (back 1) (back 1))),
     (join (back 2) (back 2)),
     (join (back 2) (forth 2)),
     (join (forth 2) (back 2)),
     (join (forth 2) (forth 2)),
     (join (join (forth 2) tip) (back 1))] (by decide +kernel)
  have w13 := clause l (join (join (back 1) (back 1)) (join tip (back 2)))
    [(join (back 1) (join tip (back 2))),
     (join (back 2) (back 2)),
     (join (back 2) (forth 2)),
     (join (forth 2) (back 2)),
     (join (forth 2) (forth 2)),
     (join (join (back 1) (back 1)) (back 1))] (by decide +kernel)
  have w14 := clause l (join (join (forth 2) tip) (join tip (back 2)))
    [(join (back 1) (join tip (back 2))),
     (join (back 2) (back 2)),
     (join (back 2) (forth 2)),
     (join (forth 2) (back 2)),
     (join (forth 2) (forth 2)),
     (join (join (forth 2) tip) (back 1))] (by decide +kernel)
  have w15 := clause l (join (join (back 1) (back 1)) (join (back 1) (back 1)))
    [(join (back 1) (join (back 1) (back 1))),
     (join (back 2) (back 2)),
     (join (back 2) (forth 2)),
     (join (forth 2) (back 2)),
     (join (forth 2) (forth 2)),
     (join (join (back 1) (back 1)) (back 1))] (by decide +kernel)
  clear l s
  simp only [Hit,or_false] at *
  grind

#print axioms barrier6
#print axioms barrier5
end Bounds562.Step.Barrier
