import ErdosGraph3.OctetFrame
import ErdosGraph3.OctetBits

/-!
# The six cuts of four chosen rows

The order of the edges is 01, 02, 12, 03, 13, 23. We encode
all admissible columns at once, by the bits in a natural number.
A colour change acts simultaneously on the six cuts.
-/

namespace Bounds811.Octet
open Finset

structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

def Quad.map (q : Quad) (p : I → I) : Quad :=
  ⟨rename p q.a,rename p q.b,rename p q.c,rename p q.d,rename p q.e,rename p q.f⟩

def distinct (i j k l : I) :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

instance (i j k l : I) : Decidable (distinct i j k l) := by
  unfold distinct
  infer_instance

def same (s : ℕ) (x y : I) := side s x = side s y

def Fits (q : Quad) (x y z w : I) : Prop :=
  distinct x y z w ∧ same q.a x y ∧ same q.b x z ∧ same q.c y z ∧
    same q.d x w ∧ same q.e y w ∧ same q.f z w

def separate : ℕ :=
  0x1f2f373b3d3e001f004f575b5d5e002f4f00676b6d6e0037576700737576003b5b6b7300797a003d5d6d7579007c003e5e6e767a7c0000001f2f373b3d3e00000000000000001f00008f979b9d9e2f008f00a7abadae370097a700b3b5b63b009babb300b9ba3d009dadb5b900bc3e009eaeb6babc00001f004f575b5d5e1f00008f979b9d9e00000000000000004f8f0000c7cbcdce579700c700d3d5d65b9b00cbd300d9da5d9d00cdd5d900dc5e9e00ced6dadc00002f4f00676b6d6e2f008f00a7abadae4f8f0000c7cbcdce000000000000000067a7c70000e3e5e66babcb00e300e9ea6dadcd00e5e900ec6eaece00e6eaec000037576700737576370097a700b3b5b6579700c700d3d5d667a7c70000e3e5e6000000000000000073b3d3e30000f1f275b5d5e500f100f476b6d6e600f2f400003b5b6b7300797a3b009babb300b9ba5b9b00cbd300d9da6babcb00e300e9ea73b3d3e30000f1f2000000000000000079b9d9e9f10000f87abadaeaf200f800003d5d6d7579007c3d009dadb5b900bc5d9d00cdd5d900dc6dadcd00e5e900ec75b5d5e500f100f479b9d9e9f10000f800000000000000007cbcdcecf4f80000003e5e6e767a7c003e009eaeb6babc005e9e00ced6dadc006eaece00e6eaec0076b6d6e600f2f4007abadaeaf200f8007cbcdcecf4f800000000000000000000

theorem separate_bit {i j k l : I} (h : distinct i j k l) :
    separate.testBit (pos i j k l) := by
  revert h i j k l
  decide +kernel

variable {V : Type*} [Fintype V] (F : Frame V) {i j k l : I}

def Frame.face (i j k l : I) : Quad :=
  ⟨F.wall i j,F.wall i k,F.wall j k,F.wall i l,F.wall j l,F.wall k l⟩

theorem Frame.fits (h : distinct i j k l) (v : V) :
    Fits (F.face i j k l) (F.val i v) (F.val j v) (F.val k v) (F.val l v) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨⟨F.apart _ _ a v,F.apart _ _ b v,F.apart _ _ c v,
    F.apart _ _ d v,F.apart _ _ e v,F.apart _ _ f v⟩,
    F.linked _ _ a v,F.linked _ _ b v,F.linked _ _ c v,
    F.linked _ _ d v,F.linked _ _ e v,F.linked _ _ f v⟩

def agreeWord (A B : ℕ → ℕ) (s : ℕ) :=
  (A s &&& B s) ||| (A (s ^^^ 255) &&& B (s ^^^ 255))

def Quad.word (q : Quad) :=
  separate &&& agreeWord colA colB q.a &&& agreeWord colA colC q.b &&&
    agreeWord colB colC q.c &&& agreeWord colA colD q.d &&&
    agreeWord colB colD q.e &&& agreeWord colC colD q.f

private theorem agree_bit {A B : ℕ → ℕ} {p s : ℕ} {x y : I}
    (ha : ∀ {u}, side u x → (A u).testBit p) (hb : ∀ {u}, side u y → (B u).testBit p)
    (he : same s x y) : (agreeWord A B s).testBit p := by
  have hh (i : I) : side (s ^^^ 255) i = !(side s i) := by
    have ho : (255:ℕ).testBit i.val := by revert i; decide +kernel
    simp [side,Nat.testBit_xor,ho]
  simp only [agreeWord,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  unfold same at he
  cases h : side s y with
  | true => exact .inl ⟨ha (he.trans h),hb h⟩
  | false => exact .inr ⟨ha (by rw [hh,he,h];rfl),hb (by rw [hh,h];rfl)⟩

theorem Fits.bit {q : Quad} (h : Fits q i j k l) : q.word.testBit (pos i j k l) := by
  obtain ⟨h,a,b,c,d,e,f⟩ := h
  simp only [Quad.word,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨separate_bit h,agree_bit liftA liftB a⟩,agree_bit liftA liftC b⟩,
    agree_bit liftB liftC c⟩,agree_bit liftA liftD d⟩,agree_bit liftB liftD e⟩,
    agree_bit liftC liftD f⟩

#print axioms separate_bit
#print axioms Fits.bit
end Bounds811.Octet
