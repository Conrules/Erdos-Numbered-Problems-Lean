import ErdosGraph3.ParityV132Family
import ErdosGraph3.ParityCoverSeed

/-!
# An eight-colour seed

All 53 unmarked copies are independent. A disjoint set consists
of 23 old vertices and five tips. The graph has 1824 edges.
-/

namespace Bounds1013.Parity
open Bounds1011
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

namespace V132

instance : DecidableRel L.G.Adj := edgeDec
instance (i : I) : DecidablePred (L.zone i) :=
  inferInstanceAs (DecidablePred (zone i))
instance : DecidableRel L.apart := inferInstanceAs (DecidableRel apart)

def left (x : V) : Prop := (17870282221894500352 : ℕ).testBit x.val = true
def tips (i : I) : Prop := (214 : ℕ).testBit i.val = true

instance : DecidablePred left :=
  fun x => inferInstanceAs (Decidable ((17870282221894500352 : ℕ).testBit x.val = true))
instance : DecidablePred tips :=
  fun i => inferInstanceAs (Decidable ((214 : ℕ).testBit i.val = true))

theorem count : darts L.G = 1208 := by decide +kernel
theorem incident : L.inc = 297 := by decide +kernel
theorem volume : L.volume = 309 := by decide +kernel
theorem internal : L.internal = 78 := by decide +kernel
theorem memberships : L.memberships = 18 := by decide +kernel
theorem apart_count : L.pairs = 57 := by decide +kernel

theorem seed : Seed 7 132 1824 53 28 := by
  apply L.seed left tips free obstruction
  · exact (show ∀ x y, left x → left y → edge x y → False from by decide +kernel)
  · exact (show ∀ x i, left x → tips i → plain x = false → zone i x → False from
      by decide +kernel)
  · rw [marked, Fintype.card_fin, Fintype.card_fin]
  · rw [incident,count,volume]
  · rw [marked,Fintype.card_fin]
  · decide +kernel

#print axioms seed
end V132

end Bounds1013.Parity
