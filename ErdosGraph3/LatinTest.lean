import ErdosGraph3.LatinGenerate

/-!
# Testing pairwise compatibility of the rows

For a Latin square without a rainbow two-by-four subrectangle,
the relative permutation of any two rows is fixed-point-free
and must have a three-cycle. After renaming, the initial two
rows are the identity and either a (3,3,2) or a (3,5) permutation.

The remaining rows may be sorted on their first value. At each
level, filter the future pool using the chosen row.
-/

namespace Bounds811.Latin

def base : Row := (0x87654321, 0x87654321)
def short : Row := (0x78465132, 0x78546213)
def long : Row := (0x48765132, 0x76548213)

def step (a b : Row) (i : ℕ) := read b (back a i)

def third (a b : Row) (i : ℕ) : Bool :=
  step a b (step a b (step a b i)) == i

def triangle (a b : Row) : Bool := (List.range 8).any (third a b)

def compatible (a b : Row) : Bool :=
  (List.range 8).all (fun i => read a i != read b i) && triangle a b

def seed (a : Row) : List Row :=
  pool (fun i j => j != i && j != read a i)
    (fun b => triangle base b && triangle a b)

def dead : ℕ → ℕ → List Row → Bool
  | 0, _, _ => false
  | n+1, k, s =>
    s.all fun a =>
      if read a 0 == k then
        dead n (k+1) (s.filter fun b => k < read b 0 && compatible a b)
      else true

end Bounds811.Latin
