import ErdosGraph3.CubeFront

/-!
# Comparing the cut at two different predecessor words

If two missing coordinates have a present bit strictly between
them, every positive predecessor test at the earlier one forces
all the predecessor tests at the later one. In one direction the
intermediate bit is used as a common deletion. In the other the
earlier missing position absorbs a bit moved from the right.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I B : Finset V} {i j a b c : V}
  {x y : Finset V} {f : Rules V}

theorem Orbit.change (h : Orbit B x y) (ni : i ∉ B) (nb : b ∉ B) :
    Orbit B (insert i (x.erase b)) (insert i (y.erase b)) := by
  intro p hp
  apply h (fun z => p (insert i (z.erase b)))
  intro a ha c hc z na nc
  have ai : a ≠ i := fun e => ni (e ▸ ha)
  have ci : c ≠ i := fun e => ni (e ▸ hc)
  have ab : a ≠ b := fun e => nb (e ▸ ha)
  have cb : c ≠ b := fun e => nb (e ▸ hc)
  dsimp only
  rw [erase_insert_of_ne ab,erase_insert_of_ne cb,insert_comm i a,insert_comm i c]
  exact hp _ ha _ hc _ (by simp [ai,na]) (by simp [ci,nc])

theorem Seen.shift (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I)
    (lt : i < j) (ni : i ∉ x) (nj : j ∉ x) (b' : b ∈ post I j) (bx : b ∈ x)
    (t : Seen I f i x) : Seen I f j (insert i (x.erase b)) := by
  obtain ⟨y,g,a,u,na,p,q⟩ := t
  obtain ⟨ha,ai⟩ := mem_pre.mp u
  obtain ⟨hb,jb⟩ := mem_post.mp b'
  have ib := lt.trans jb
  have aj := ai.trans lt
  have ab := ai.trans ib
  have ui : i ∉ pre I i := by simp
  have ub : b ∉ pre I i := by simp [ib.not_gt]
  have iy := mt (g.outside ui).mpr ni
  have jy := mt (g.outside (show j ∉ pre I i by simp [lt.not_gt])).mpr nj
  have by' := (g.outside ub).mp bx
  have k : pre I i ⊆ pre I j := fun _ v =>
    mem_pre.mpr ⟨(mem_pre.mp v).1,(mem_pre.mp v).2.trans lt⟩
  refine ⟨_,(g.change ui ub).mono k,a,k u,by simp [ai.ne,na],?_,?_⟩
  · have z := h a ha i hi b hb (.inr ⟨ai,ab⟩) (y.erase b)
      (by simp [iy]) (notMem_erase _ _)
    rwa [z,insert_erase by']
  · have z := h a ha j hj b hb (.inr ⟨aj,ab⟩) (insert i (y.erase b))
      (by simp [lt.ne',jy]) (by simp [ib.ne'])
    rwa [z,insert_comm b i,insert_erase by']

theorem Seen.bridge (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I)
    (lt : i < j) (ni : i ∉ x) (nj : j ∉ x)
    (ic : c ∈ post I i) (cj : c ∈ pre I j) (cx : c ∈ x)
    (ha : a ∈ I) (ax : a ∈ x) (hb : b ∈ I) (bx : b ∈ x)
    (v : Seen I f i (x.erase a)) : Seen I f j (x.erase b) := by
  have general (d : V) (r : Seen I f i (x.erase d)) : Seen I f j (x.erase d) :=
    Seen.mono h hi hj lt (by simp [ni]) (by simp [nj]) r
  have ai : a ≠ i := by rintro rfl; contradiction
  have bj : b ≠ j := by rintro rfl; contradiction
  rcases ai.lt_or_gt with l|l
  · rcases bj.lt_or_gt with r|r
    · exact (Seen.pre_iff (Orbit.erase_pair (mem_pre.mpr ⟨ha,l.trans lt⟩)
        (mem_pre.mpr ⟨hb,r⟩) ax bx)).mp (general a v)
    · have ab := l.trans (lt.trans r)
      have w := Seen.shift h hi hj lt (by simp [ni]) (by simp [nj])
        (mem_post.mpr ⟨hb,r⟩) (mem_erase.mpr ⟨ab.ne',bx⟩) v
      have e := Orbit.swap (mem_pre.mpr ⟨hi,lt⟩) (mem_pre.mpr ⟨ha,l.trans lt⟩)
        (x := (x.erase a).erase b) (by simp [ni]) (by simp)
      have y := (Seen.pre_iff e).mp w
      rwa [erase_right_comm,insert_erase (mem_erase.mpr ⟨ab.ne,ax⟩)] at y
  · rcases bj.lt_or_gt with r|r
    · have y := (Seen.post_iff h hi (Orbit.erase_pair
        (mem_post.mpr ⟨ha,l⟩) ic ax cx)).mp v
      exact (Seen.pre_iff (Orbit.erase_pair cj (mem_pre.mpr ⟨hb,r⟩) cx bx)).mp (general c y)
    · exact general b ((Seen.post_iff h hi (Orbit.erase_pair
        (mem_post.mpr ⟨ha,l⟩) (mem_post.mpr ⟨hb,lt.trans r⟩) ax bx)).mp v)

#print axioms Seen.shift
#print axioms Seen.bridge
end Bounds86
