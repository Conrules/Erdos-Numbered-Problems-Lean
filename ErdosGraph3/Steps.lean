import ErdosGraph3.Fast

namespace Bounds112

def Allowed (n b : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, x < n) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → b.testBit (gap n x y) = true

def Cap (n b k : ℕ) : Prop :=
  ∀ s, Allowed n b s → s.card ≤ k

/-- A step removes one unoriented displacement x and n-x.
If that displacement occurs, move one endpoint to 0. Every other
point different from both endpoints must belong to the mask m. -/
def stepOK (n b x m b' : ℕ) : Bool :=
  allLess n fun y =>
    (!b.testBit y || y == x || y == n-x || b'.testBit y) &&
    (y == 0 || y == x || !b.testBit y || !b.testBit (gap n x y) || m.testBit y)

theorem gap_inj {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n)
    (he : gap n u v = gap n u w) : v = w := by
  unfold gap at he
  split_ifs at he <;> omega

theorem gap_move {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) :
    gap n (gap n u v) (gap n u w) = gap n v w := by
  unfold gap
  split_ifs <;> omega

theorem gap_rev {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    gap n v u = n - gap n u v := by
  unfold gap
  split_ifs <;> omega

theorem empty_cap {n k : ℕ} (hk : 1 ≤ k) : Cap n 0 k := by
  intro s hs
  by_cases hn : s.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have he : s ⊆ {x} := by
      intro y hy
      apply Finset.mem_singleton.mpr
      by_contra h
      have hb := hs.2 y hy x hx h
      simp at hb
    have := Finset.card_le_card he
    simpa using this.trans (by simpa using hk : ({x} : Finset ℕ).card ≤ k)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem cap_step {n b k x m b' a : ℕ} (hk : 2 ≤ k) (hx : x < n)
    (hc : stepOK n b x m b' = true)
    (ht : checked n b a m (k-1) = true)
    (hp : Cap n b' k) : Cap n b k := by
  intro s hs
  by_cases he : ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ gap n u v = x
  · obtain ⟨u,hu,v,hv,huv,hxv⟩ := he
    have hu' := hs.1 u hu
    have hv' := hs.1 v hv
    let r := (s.erase u).erase v
    let t := r.image (gap n u)
    have hr : ∀ w ∈ r, w ∈ s := fun w hw =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    have htcard : t.card = r.card :=
      Finset.card_image_of_injOn fun y hy z hz =>
        gap_inj hu' (hs.1 _ (hr _ hy)) (hs.1 _ (hr _ hz))
    have hf : Fits n m t := by
      intro y hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hwv,hwe⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwu,hws⟩ := Finset.mem_erase.mp hwe
      have hw' := hs.1 w hws
      have hy' := gap_lt hu' hw'
      have hxy : gap n u w ≠ x := fun he => hwv (gap_inj hu' hw' hv' (he.trans hxv.symm))
      have hzero : gap n u w ≠ 0 := by
        unfold gap
        split <;> omega
      have hbw := hs.2 u hu w hws hwu.symm
      have hbv := hs.2 v hv w hws hwv.symm
      have hmove := gap_move hu' hv' hw'
      rw [hxv] at hmove
      have hk' := less_sound hc hy'
      rw [Bool.and_eq_true] at hk'
      have hok := hk'.2
      simp [hxy,hzero,hbw,hmove,hbv] at hok
      exact ⟨hy',hok⟩
    have hsep : ∀ i ∈ t, ∀ j ∈ t, i < j → b.testBit (n-j+i) = true := by
      intro i hi j hj hij
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
      have hy' := hs.1 _ (hr _ hy)
      have hz' := hs.1 _ (hr _ hz)
      have hne : z ≠ y := fun he => Nat.ne_of_gt hij (congrArg (gap n u) he)
      have hm := gap_move hu' hz' hy'
      have hj' := gap_lt hu' hz'
      have he : n - gap n u z + gap n u y = gap n (gap n u z) (gap n u y) := by
        generalize gap n u z = v₁ at hij hj' ⊢
        generalize gap n u y = v₂ at hij ⊢
        rw [gap,if_neg (not_le_of_gt hij)]
        omega
      rw [he,hm]
      exact hs.2 z (hr _ hz) y (hr _ hy) hne
    have h1 := checked_sound ht hf hsep
    have h2 := Finset.card_erase_add_one hu
    have h3 : r.card + 1 = (s.erase u).card := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.symm,hv⟩)
    omega
  · apply hp s
    refine ⟨hs.1, ?_⟩
    intro u hu v hv huv
    have hu' := hs.1 u hu
    have hv' := hs.1 v hv
    have h1 : gap n u v ≠ x := fun h => he ⟨u,hu,v,hv,huv,h⟩
    have h2 : gap n u v ≠ n-x := by
      intro h
      have hr := gap_rev hu' hv' huv
      exact he ⟨v,hv,u,hu,huv.symm,by omega⟩
    have hk' := less_sound hc (gap_lt hu' hv')
    rw [Bool.and_eq_true] at hk'
    have hok := hk'.1
    simpa [hs.2 u hu v hv huv,h1,h2] using hok

theorem lower_of_cap {n d b k : ℕ} (hd : sumFree n d = true)
    (hm : marks n d b = true) (hc : Cap n b k) : n + 1 ≤ dirRamsey3 (k+1) := by
  by_contra! hn
  have hn' := Nat.le_of_lt_succ hn
  rcases threshold (k+1) (graph n d _) with ⟨s,hcard,hi⟩ | ht
  · let t := s.image Fin.val
    have he : t.card = s.card := Finset.card_image_of_injOn fun x _ y _ h => Fin.ext h
    have ha : Allowed n b t := by
      constructor
      · intro x hx
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        exact u.isLt.trans_le hn'
      · intro x hx y hy hxy
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        have hu' := u.isLt.trans_le hn'
        have hv' := v.isLt.trans_le hn'
        have hne : u ≠ v := fun e => hxy (congrArg Fin.val e)
        have h1 := hi u hu v hv hne
        have h2 := hi v hv u hu hne.symm
        unfold graph at h1 h2
        have he := gap_rev hu' hv' hxy
        rw [he] at h2
        have h0 : gap n u.val v.val ≠ 0 := by unfold gap; split <;> omega
        have hok := less_sound hm (gap_lt hu' hv')
        simpa [h0,h1,h2] using hok
    have := hc _ ha
    omega
  · exact no_triangle hn' hd ht

theorem split_checked {n b a m k : ℕ} (hk : k ≠ 0)
    (hs : checked n b a (m % 2^m.log2) k = true)
    (ht : checked n b a ((m % 2^m.log2) &&& (b >>> (n-m.log2))) (k-1) = true) :
    checked n b (a+1) m k = true := by
  change (k != 0 && (m == 0 || (checked n b a (m % 2^m.log2) k &&
    checked n b a ((m % 2^m.log2) &&& (b >>> (n-m.log2))) (k-1)))) = true
  simp [hk,hs,ht]

end Bounds112
