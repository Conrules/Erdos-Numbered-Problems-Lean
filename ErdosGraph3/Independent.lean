import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Max

/-!
An upper certificate for difference graphs. A bit in position i of b permits
two selected integers to be at distance i. The mask m records possible vertices.
No assumption about the search that found b occurs in this verification.
-/
namespace Bounds112

def Fits (w m : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, x < w ∧ m.testBit x = true

def Separated (b : ℕ) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → b.testBit (y - x) = true

/-- The current candidate set has no admissible subset of size k.
The two recursive calls skip position 0 and take position 0, respectively. -/
def cert (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, k => k != 0
  | _ + 1, _, 0 => false
  | w + 1, m, k + 1 =>
    m == 0 || (cert b w (m >>> 1) (k + 1) &&
      (m &&& 1 == 0 || cert b w ((m &&& b) >>> 1) k))

private theorem shift_image {w b m : ℕ} {s : Finset ℕ}
    (hp : ∀ x ∈ s, 0 < x)
    (h : Fits (w + 1) m s) (hs : Separated b s) :
    (s.image Nat.pred).card = s.card ∧
    Fits w (m >>> 1) (s.image Nat.pred) ∧ Separated b (s.image Nat.pred) := by
  refine ⟨Finset.card_image_of_injOn (fun x hx y hy hxy =>
    Nat.pred_inj (hp x hx) (hp y hy) hxy), ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hw,hm⟩ := h x hx
    have hx' := Nat.succ_pred_eq_of_pos (hp x hx)
    rw [Nat.testBit_shiftRight, show 1 + x.pred = x by omega]
    exact ⟨by omega,hm⟩
  · intro a ha c hc hac
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hc
    have hx' := Nat.succ_pred_eq_of_pos (hp x hx)
    have hy' := Nat.succ_pred_eq_of_pos (hp y hy)
    rw [show y.pred - x.pred = y - x by omega]
    exact hs x hx y hy (by omega)

theorem cert_sound {b w m k : ℕ} (h : cert b w m k = true)
    {s : Finset ℕ} (hf : Fits w m s) (hs : Separated b s) : s.card < k := by
  induction w generalizing m k s with
  | zero =>
    have hn : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := (hf x hx).1
      omega
    simp [cert] at h
    simp only [hn,Finset.card_empty]
    omega
  | succ w ih =>
    cases k with
    | zero => simp [cert] at h
    | succ k =>
      by_cases hm : m = 0
      · have hn : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          have ht := (hf x hx).2
          simp [hm] at ht
        simp [hn]
      simp only [cert, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hskip,htake⟩ := h.resolve_left hm
      by_cases h0 : 0 ∈ s
      · have hp : ∀ x ∈ s.erase 0, 0 < x := fun x hx =>
          Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
        have ht : m &&& 1 ≠ 0 := by
          have hbit := (hf 0 h0).2
          rw [Nat.testBit_zero,decide_eq_true_eq] at hbit
          rw [Nat.and_one_is_mod,hbit]
          decide
        have hfit : Fits (w+1) (m &&& b) (s.erase 0) := by
          intro x hx
          have hxs := (Finset.mem_erase.mp hx).2
          have hb := hs 0 h0 x hxs (hp x hx)
          exact ⟨(hf x hxs).1, by simp [Nat.testBit_and,(hf x hxs).2,show b.testBit x = true by simpa using hb]⟩
        have hsep : Separated b (s.erase 0) := fun x hx y hy =>
          hs x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
        obtain ⟨hc,hw,hb⟩ := shift_image hp hfit hsep
        have hlt := ih (htake.resolve_left ht) hw hb
        rw [hc] at hlt
        have := Finset.card_erase_add_one h0
        omega
      · have hp : ∀ x ∈ s, 0 < x := by
          intro x hx
          exact Nat.pos_of_ne_zero (fun e => h0 (e ▸ hx))
        obtain ⟨hc,hw,hb⟩ := shift_image hp hf hs
        have hlt := ih hskip hw hb
        rwa [hc] at hlt

/-- Start at the least chosen point. All remaining points can be expressed
as positive differences from it, regardless of whether the graph is transitive. -/
theorem from_least {b w k : ℕ} (h : cert b w b k = true)
    {s : Finset ℕ} (hw : ∀ x ∈ s, x < w) (hs : Separated b s) :
    s.card < k + 1 := by
  by_cases hne : s.Nonempty
  · let a := s.min' hne
    have ha : a ∈ s := s.min'_mem hne
    have hpos : ∀ x ∈ s.erase a, a < x := by
      intro x hx
      obtain ⟨hxa,hxs⟩ := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (s.min'_le x hxs) (Ne.symm hxa)
    let t := (s.erase a).image (fun x => x - a)
    have hc : t.card = (s.erase a).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      have := hpos x hx
      have := hpos y hy
      dsimp only at he
      omega
    have hf : Fits w b t := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have hxs := (Finset.mem_erase.mp hx).2
      have := hw x hxs
      exact ⟨by omega, hs a ha x hxs (hpos x hx)⟩
    have ht : Separated b t := by
      intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
      have := hpos x hx
      have := hpos y hy
      rw [show (y-a)-(x-a) = y-x by omega]
      exact hs x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 (by omega)
    have hlt := cert_sound h hf ht
    have := Finset.card_erase_add_one ha
    omega
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

end Bounds112
