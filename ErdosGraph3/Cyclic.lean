import ErdosGraph3.Directed

namespace Bounds112

/-- A forward difference on [0,n). -/
def gap (n x y : ℕ) := if x ≤ y then y-x else n+y-x

def wrap (n x y : ℕ) := if x+y < n then x+y else x+y-n

def graph (n d N : ℕ) (x y : Fin N) := d.testBit (gap n x.val y.val) = true

def allLess : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allLess n f

theorem less_sound {n : ℕ} {f : ℕ → Bool} (h : allLess n f = true)
    {x : ℕ} (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLess,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl|he
    · exact h.1
    · exact ih h.2 he

/-- Check D∩(D+D) = ∅, modular addition taken in Z/n. -/
def sumFree (n d : ℕ) : Bool := allLess n fun x =>
  !d.testBit x || allLess n fun y => !d.testBit y || !d.testBit (wrap n x y)

/-- All positive non-edge differences must be marked. -/
def marks (n d b : ℕ) : Bool := allLess n fun x =>
  (x == 0 || d.testBit x || d.testBit (n-x)) || b.testBit x

theorem gap_lt {n x y : ℕ} (hx : x < n) (hy : y < n) : gap n x y < n := by
  unfold gap
  split <;> omega

theorem gap_add {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    wrap n (gap n x y) (gap n y z) = gap n x z := by
  unfold wrap gap
  split_ifs <;> omega

theorem no_triangle {n d N : ℕ} (hn : N ≤ n) (hd : sumFree n d = true) :
    ¬ Triangle (graph n d N) := by
  rintro ⟨x,y,z,_,_,_,hxy,hyz,hxz⟩
  have hx := x.isLt.trans_le hn
  have hy := y.isLt.trans_le hn
  have hz := z.isLt.trans_le hn
  unfold graph at hxy hyz hxz
  have h := less_sound hd (gap_lt hx hy)
  simp only [hxy,Bool.not_true,Bool.false_or] at h
  have he := less_sound h (gap_lt hy hz)
  simp [hyz,gap_add hx hy hz,hxz] at he

theorem no_large {n d b k N : ℕ} (hn : N ≤ n) (hm : marks n d b = true)
    (hc : cert b n b k = true) {s : Finset (Fin N)} (hs : Independent (graph n d N) s) :
    s.card < k+1 := by
  let t := s.image Fin.val
  have he : t.card = s.card := Finset.card_image_of_injOn fun x _ y _ h => Fin.ext h
  rw [← he]
  apply from_least hc
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.isLt.trans_le hn
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc',rfl⟩ := Finset.mem_image.mp hy
    have ha' := a.isLt.trans_le hn
    have hc'' := c.isLt.trans_le hn
    have hne : a ≠ c := fun e => Nat.ne_of_lt h (congrArg Fin.val e)
    have h1 := hs a ha c hc' hne
    have h2 := hs c hc' a ha hne.symm
    simp only [graph,gap,if_pos h.le,if_neg (not_le_of_gt h)] at h1 h2
    have hm' := less_sound hm (show c.val-a.val < n by omega)
    rw [show n-(c.val-a.val) = n+a.val-c.val by omega] at hm'
    simp [show c.val-a.val ≠ 0 by omega,h1,h2] at hm'
    exact hm'

/-- Existence of an explicit witness on n vertices, and on every smaller order by restriction. -/
theorem cyclic_lower {n d b k : ℕ} (hd : sumFree n d = true)
    (hm : marks n d b = true) (hc : cert b n b k = true) :
    n + 1 ≤ dirRamsey3 (k+1) := by
  by_contra! hn
  have hn' := Nat.le_of_lt_succ hn
  rcases threshold (k+1) (graph n d _) with ⟨s,hcard,hi⟩ | ht
  · exact (Nat.not_lt_of_ge hcard) (no_large hn' hm hc hi)
  · exact no_triangle hn' hd ht

end Bounds112
