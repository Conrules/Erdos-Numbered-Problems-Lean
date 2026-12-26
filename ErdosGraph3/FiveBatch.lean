import ErdosGraph3.FiveCache

/-!
# Small batches for independent kernel reduction

The same equality tests are run on the underlying natural numbers.
The split after five or six colours bounds the size of each check.
-/

namespace Bounds811.Five.Atlas
variable {m : ℕ} (D : Atlas m)

def fast2 (a b : ℕ) : ℕ :=
  bif Nat.beq b a then 0 else 1

def fast3 (a b c : ℕ) : ℕ :=
  3 * (fast2 a b) + (bif Nat.beq c a then 0 else bif Nat.beq c b then 1 else 2)

def fast4 (a b c d : ℕ) : ℕ :=
  4 * (fast3 a b c) + (bif Nat.beq d a then 0 else bif Nat.beq d b then 1 else bif Nat.beq d c then 2 else 3)

def fast5 (a b c d e : ℕ) : ℕ :=
  5 * (fast4 a b c d) + (bif Nat.beq e a then 0 else bif Nat.beq e b then 1 else bif Nat.beq e c then 2 else bif Nat.beq e d then 3 else 4)

def fast6 (a b c d e f : ℕ) : ℕ :=
  6 * (fast5 a b c d e) + (bif Nat.beq f a then 0 else bif Nat.beq f b then 1 else bif Nat.beq f c then 2 else bif Nat.beq f d then 3 else bif Nat.beq f e then 4 else 5)

def fast7 (a b c d e f g : ℕ) : ℕ :=
  useNat (7 * (fast6 a b c d e f) + (bif Nat.beq g a then 0 else bif Nat.beq g b then 1 else bif Nat.beq g c then 2 else bif Nat.beq g d then 3 else bif Nat.beq g e then 4 else bif Nat.beq g f then 5 else 6)) rank7

def fast8 (a b c d e f g h : ℕ) : ℕ :=
  useNat (8 * (fast7 a b c d e f g) + (bif Nat.beq h a then 0 else bif Nat.beq h b then 1 else bif Nat.beq h c then 2 else bif Nat.beq h d then 3 else bif Nat.beq h e then 4 else bif Nat.beq h f then 5 else bif Nat.beq h g then 6 else 7)) rank8

def fast9 (a b c d e f g h i : ℕ) : ℕ :=
  9 * (fast8 a b c d e f g h) + (bif Nat.beq i a then 0 else bif Nat.beq i b then 1 else bif Nat.beq i c then 2 else bif Nat.beq i d then 3 else bif Nat.beq i e then 4 else bif Nat.beq i f then 5 else bif Nat.beq i g then 6 else bif Nat.beq i h then 7 else 8)

def lookup (a b c d e f g h i : C m) : ℤ :=
  useNat (fast9 a.val b.val c.val d.val e.val f.val g.val h.val i.val) (fun x => decode (D.total x))

def quickTen (a b c d e f g h i j : C m) : ℤ :=
  D.lookup f j i d b g e c h +
  D.lookup e h j a d g c f i +
  D.lookup g j d h a e i b f +
  D.lookup h i c g a b j e f +
  D.lookup b i g c a h f d j +
  D.lookup a g h b c i d e j +
  D.lookup c f e b a d i h j +
  D.lookup b d f a c e g i j +
  D.lookup d e a f b c j g h +
  D.lookup a c b e d f h g i

def quickPatterns (den : ℤ) (a b c d : C m) : Bool :=
  scan (extent a b c d) fun e =>
  let k := bump (extent a b c d) e
  scan k fun f =>
  let k := bump k f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  let k := bump k i
  scan k fun j =>
  decide (den * D.quickTen a b c d e f g h i j ≤ -(20 * scale))


private theorem cmp (x y : C m) (i j : ℕ) :
    (bif Nat.beq x.val y.val then i else j) = if x = y then i else j := by
  by_cases h : x = y
  · simp [h]
  · have hn : x.val ≠ y.val := fun e => h (Fin.ext e)
    have b : Nat.beq x.val y.val = false := by
      cases e : Nat.beq x.val y.val
      · rfl
      · exact False.elim (hn (Nat.eq_of_beq_eq_true e))
    simp [b,h]

theorem lookup_eq (a b c d e f g h i : C m) :
    D.lookup a b c d e f g h i = D.entry a b c d e f g h i := by
  simp only [lookup,fast9,fast8,fast7,fast6,fast5,fast4,fast3,fast2,useNat_eq,cmp,
    entry,key9,key8,key7,key6,key5,key4,key3,key2]

theorem quick_eq (den : ℤ) : D.quickPatterns den = D.patterns den := by
  have h : D.quickTen = D.ten := by
    funext a b c d e f g h i j
    simp only [quickTen,ten,lookup_eq]
  funext a b c d
  unfold quickPatterns
  rw [h]
  rfl

def part5 (a b c d e : C m) : Bool :=
  let k := bump (extent a b c d) e
  scan k fun f =>
  let k := bump k f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  D.entry a b c d e f g h i == D.fastScore a b c d e f g h i

def part6 (den : ℤ) (a b c d e f : C m) : Bool :=
  let k := bump (bump (extent a b c d) e) f
  scan k fun g =>
  let k := bump k g
  scan k fun h =>
  let k := bump k h
  scan k fun i =>
  let k := bump k i
  scan k fun j =>
  decide (den * D.quickTen a b c d e f g h i j ≤ -(20 * scale))

def batch5 (P : C m → C m → C m → C m → C m → Bool) : Bool :=
  beginning fun a b c d => scan (extent a b c d) (P a b c d)

def batch6 (P : C m → C m → C m → C m → C m → C m → Bool) : Bool :=
  batch5 fun a b c d e => scan (bump (extent a b c d) e) (P a b c d e)

theorem combine {den : ℤ} (a : beginning D.margins = true)
    (b : batch5 D.part5 = true) (c : batch6 (D.part6 den) = true) :
    D.Valid den := by
  apply D.verify a
  · rw [← D.fastEntries_eq]
    exact b
  · rw [← D.quick_eq]
    exact c

end Bounds811.Five.Atlas
