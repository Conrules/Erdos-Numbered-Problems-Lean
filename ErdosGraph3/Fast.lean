import ErdosGraph3.Cyclic

namespace Bounds112

def checked (n b : ℕ) : ℕ → ℕ → ℕ → Bool := Nat.rec
  (fun m k => m == 0 && k != 0)
  (fun _ recCall m k => k != 0 &&
      (m == 0 ||
        (let x := Nat.log2 m
         let r := m % (2^x)
         recCall r k && recCall (r &&& (b >>> (n-x))) (k-1))))

theorem checked_sound {n b a m k : ℕ} (h : checked n b a m k = true)
    {s : Finset ℕ} (hf : Fits n m s)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x < y → b.testBit (n-y+x) = true) : s.card < k := by
  induction a generalizing m k s with
  | zero =>
    change (m == 0 && k != 0) = true at h
    simp at h
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have hb := (hf x hx).2
      simp [h.1] at hb
    rw [he,Finset.card_empty]
    omega
  | succ a ih =>
    let p := m.log2
    let r := m % (2^p)
    change (k != 0 && (m == 0 || (checked n b a r k &&
      checked n b a (r &&& (b >>> (n-p))) (k-1)))) = true at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨hpos,hm|⟨hk,ht⟩⟩ := h
    · have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have hb := (hf x hx).2
        simp [hm] at hb
      rw [he,Finset.card_empty]
      omega
    have hsmall : ∀ x ∈ s, x ≠ p → x < p := by
      intro x hx hne
      have hb := (hf x hx).2
      have he : m ≠ 0 := by intro he; simp [he] at hb
      have hl : x ≤ p := (Nat.le_log2 he).2 (le_of_not_gt
        (fun hlt => by rw [Nat.testBit_lt_two_pow hlt] at hb; contradiction))
      omega
    have hr : ∀ x ∈ s, x ≠ p → r.testBit x = true := by
      intro x hx hne
      simp [r,Nat.testBit_mod_two_pow,hsmall x hx hne,(hf x hx).2]
    by_cases hp : p ∈ s
    · have ht' : Fits n (r &&& (b >>> (n-p))) (s.erase p) := by
        intro x hx
        obtain ⟨hne,hxs⟩ := Finset.mem_erase.mp hx
        have hlt := hsmall x hxs hne
        exact ⟨(hf x hxs).1,by simp [Nat.testBit_and,Nat.testBit_shiftRight,hr x hxs hne,hs x hxs p hp hlt]⟩
      have hl := ih ht ht' (fun x hx y hy => hs x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2)
      have he := Finset.card_erase_add_one hp
      omega
    · apply ih hk _ hs
      intro x hx
      have hne : x ≠ p := fun e => hp (e ▸ hx)
      exact ⟨(hf x hx).1,hr x hx hne⟩

end Bounds112
