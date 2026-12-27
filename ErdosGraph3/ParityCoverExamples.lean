import ErdosGraph3.ParityU71Family
import ErdosGraph3.ParityU84Family
import ErdosGraph3.ParityCoverSeed

/-!
# Two seven-colour seeds

At order 71 we take the 24 copies, and eleven old vertices with
six of the seven tips. At order 84 the 37 copies are accompanied
by twenty old vertices and all four tips. The latter leaves only
23 vertices outside the two independent sets.
-/

namespace Bounds1013.Parity
open Bounds1011
set_option maxHeartbeats 50000000
set_option maxRecDepth 16000

namespace U71

instance : DecidableRel L.G.Adj := edgeDec
instance (i : I) : DecidablePred (L.zone i) :=
  inferInstanceAs (DecidablePred (zone i))
instance : DecidableRel L.apart := inferInstanceAs (DecidableRel apart)

def left (x : V) : Prop := (921807361184 : ℕ).testBit x.val = true
def tips (i : I) : Prop := (123 : ℕ).testBit i.val = true

instance : DecidablePred left :=
  fun x => inferInstanceAs (Decidable ((921807361184 : ℕ).testBit x.val = true))
instance : DecidablePred tips :=
  fun i => inferInstanceAs (Decidable ((123 : ℕ).testBit i.val = true))

theorem count : darts L.G = 426 := by decide +kernel
theorem incident : L.inc = 160 := by decide +kernel
theorem volume : L.volume = 125 := by decide +kernel
theorem internal : L.internal = 56 := by decide +kernel
theorem memberships : L.memberships = 17 := by decide +kernel
theorem apart_count : L.pairs = 41 := by decide +kernel

theorem seed : Seed 6 71 604 24 17 := by
  apply L.seed left tips free obstruction
  · exact (show ∀ x y, left x → left y → edge x y → False from by decide +kernel)
  · exact (show ∀ x i, left x → tips i → plain x = false → zone i x → False from
      by decide +kernel)
  · rw [marked, Fintype.card_fin, Fintype.card_fin]
  · rw [incident,count,volume]
  · rw [marked,Fintype.card_fin]
  · decide +kernel

#print axioms seed
end U71

namespace U84

instance : DecidableRel L.G.Adj := edgeDec
instance (i : I) : DecidablePred (L.zone i) :=
  inferInstanceAs (DecidablePred (zone i))
instance : DecidableRel L.apart := inferInstanceAs (DecidableRel apart)

def left (x : V) : Prop := (4398042316800 : ℕ).testBit x.val = true
def tips (i : I) : Prop := (15 : ℕ).testBit i.val = true

instance : DecidablePred left :=
  fun x => inferInstanceAs (Decidable ((4398042316800 : ℕ).testBit x.val = true))
instance : DecidablePred tips :=
  fun i => inferInstanceAs (Decidable ((15 : ℕ).testBit i.val = true))

theorem count : darts L.G = 446 := by decide +kernel
theorem incident : L.inc = 75 := by decide +kernel
theorem volume : L.volume = 116 := by decide +kernel
theorem internal : L.internal = 16 := by decide +kernel
theorem memberships : L.memberships = 6 := by decide +kernel
theorem apart_count : L.pairs = 13 := by decide +kernel

theorem seed : Seed 6 84 710 37 24 := by
  apply L.seed left tips free obstruction
  · exact (show ∀ x y, left x → left y → edge x y → False from by decide +kernel)
  · exact (show ∀ x i, left x → tips i → plain x = false → zone i x → False from
      by decide +kernel)
  · rw [marked, Fintype.card_fin, Fintype.card_fin]
  · rw [incident,count,volume]
  · rw [marked,Fintype.card_fin]
  · decide +kernel

#print axioms seed
end U84

end Bounds1013.Parity
