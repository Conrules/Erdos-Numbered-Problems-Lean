import ErdosGraph3.OctetMasks

/-!
# Bit sets for simultaneous tests on four entries

A bit at a+8b+64c+512d designates a column of four colours.
The tests use only inclusions of the appropriate bits. A zero
intersection certifies the impossibility of the column.
-/

namespace Bounds811.Octet
open Finset

def pos (a b c d : I) := a.val+8*b.val+64*c.val+512*d.val

def ones (n : ℕ) := 2^n-1

def block (n s : ℕ) (i : I) :=
  if side s i then ones n <<< (n*i.val) else 0

def band (n s : ℕ) :=
  block n s 0 ||| (block n s 1 ||| (block n s 2 ||| (block n s 3 ||| (block n s 4 ||| (block n s 5 ||| (block n s 6 ||| (block n s 7)))))))

def tile (n z : ℕ) :=
  (z <<< (n*0)) ||| ((z <<< (n*1)) ||| ((z <<< (n*2)) ||| ((z <<< (n*3)) ||| ((z <<< (n*4)) ||| ((z <<< (n*5)) ||| ((z <<< (n*6)) ||| ((z <<< (n*7)))))))))

theorem bitBlock {s n x : ℕ} {i : I} (h : side s i = true) (r : x < n) :
    (block n s i).testBit (x+n*i.val) = true := by
  simp [block,h,ones,Nat.testBit_shiftLeft,r]

theorem bitBand {s n x : ℕ} {i : I} (h : side s i = true) (r : x < n) :
    (band n s).testBit (x+n*i.val) = true := by
  simp only [band,Nat.testBit_or,Bool.or_eq_true]
  fin_cases i
  · exact Or.inl (bitBlock h r)
  · exact Or.inr (Or.inl (bitBlock h r))
  · exact Or.inr (Or.inr (Or.inl (bitBlock h r)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (bitBlock h r))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (bitBlock h r)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (bitBlock h r))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (bitBlock h r)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bitBlock h r)))))))

theorem bitTile {n z x : ℕ} (i : I) (hx : z.testBit x = true) :
    (tile n z).testBit (x+n*i.val) = true := by
  have hh (j : ℕ) : (z <<< (n*j)).testBit (x+n*j) = true := by
    simp [Nat.testBit_shiftLeft,hx]
  simp only [tile,Nat.testBit_or,Bool.or_eq_true]
  fin_cases i
  · exact Or.inl (hh _)
  · exact Or.inr (Or.inl (hh _))
  · exact Or.inr (Or.inr (Or.inl (hh _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hh _))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh _)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh _))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hh _)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hh _))))))))

def colA (s : ℕ) := tile 512 (tile 64 (tile 8 s))
def colB (s : ℕ) := tile 512 (tile 64 (band 8 s))
def colC (s : ℕ) := tile 512 (band 64 s)
def colD (s : ℕ) := band 512 s

variable {s : ℕ} {a b c d : I}

theorem liftA (h : side s a = true) : (colA s).testBit (pos a b c d) :=
  bitTile (n:=512) (z:=tile 64 (tile 8 s)) (x:=a.val+8*b.val+64*c.val) d
    (bitTile (n:=64) (z:=tile 8 s) (x:=a.val+8*b.val) c
      (bitTile (n:=8) (z:=s) (x:=a.val) b h))

theorem liftB (h : side s b = true) : (colB s).testBit (pos a b c d) :=
  bitTile (n:=512) (z:=tile 64 (band 8 s)) (x:=a.val+8*b.val+64*c.val) d
    (bitTile (n:=64) (z:=band 8 s) (x:=a.val+8*b.val) c
      (bitBand (n:=8) h a.isLt))

theorem liftC (h : side s c = true) : (colC s).testBit (pos a b c d) :=
  bitTile (n:=512) (z:=band 64 s) (x:=a.val+8*b.val+64*c.val) d
    (bitBand (n:=64) h (show a.val+8*b.val < 64 by omega))

theorem liftD (h : side s d = true) : (colD s).testBit (pos a b c d) :=
  bitBand (n:=512) h (show a.val+8*b.val+64*c.val < 512 by omega)

#print axioms bitBand
#print axioms bitTile
#print axioms liftD
end Bounds811.Octet
