import ErdosGraph3.BoxSegment

/-!
# Random access to a certificate in kernel reduction

Rows are written as (cost,t,r,a). They are packed, from m=1
upwards, into 128-bit slots with fields of 80,16,16,16 bits.
The decoded values are the actual witnesses given to Segment.
No injectivity, range check on the input fields, or correctness
of the packing operation is needed for soundness.
-/

namespace Bounds609.Box

def packRow (q : Choice) : ℕ :=
  ((q.cost * 65536 + q.t) * 65536 + q.r) * 65536 + q.a

def pack (qs : List Choice) : ℕ :=
  qs.foldr (fun q s => packRow q + (s <<< 128)) 0

def unpack (p : ℕ) : Plan := fun m =>
  let z := p >>> ((m-1)*128)
  ⟨(z >>> 48) % 1208925819614629174706176, (z >>> 32) % 65536,
    (z >>> 16) % 65536, z % 65536⟩

def packed (qs : List Choice) : Plan := unpack (pack qs)

/-- All chunks except possibly the last have 64 entries. -/
def packedChunks (rows : List (List Choice)) : Plan :=
  unpack (rows.foldr (fun qs s => pack qs + (s <<< 8192)) 0)

end Bounds609.Box
