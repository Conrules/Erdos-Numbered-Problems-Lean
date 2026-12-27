import ErdosGraph3.OctetTriples
import ErdosGraph3.OctetGuard

/-!
# Proof checker for the four-row enumeration

For a sorted face, every three-row subpattern must have passed
the previous test. Enumerate all remaining choices of the three
cuts at the fourth row. Each 32-bit word is either zero for a
recognized case or a certificate specifying marked cells.
-/

namespace Bounds811.Octet
open Finset

abbrev Head := ℕ × ℕ × ℕ

def varied (u : Head) := diff u.1 ||| diff u.2.1 ||| diff u.2.2

def lastCuts (u : Head) (d : ℕ) :=
  let w := varied u ||| diff d
  ((after w).filter (fun e => goodThree u.1 d e)).flatMap fun e =>
    ((after (w ||| diff e)).filter fun f =>
      goodThree u.2.1 d f && goodThree u.2.2 e f).map fun f =>
        Quad.mk u.1 u.2.1 u.2.2 d e f

def trial (q : Quad) (z : ℕ) :=
  if z == 0 then guarded q else rejects q.word z

def scan : List Quad → ℕ → Bool
  | [],_ => true
  | q::qs,z => trial q (z &&& 4294967295) && scan qs (z >>> 32)

variable {V : Type*} [Fintype V] {q : Quad}

theorem trial_sound (h : Occurs V q) {z : ℕ} (ok : trial q z) :
    Certified V q := by
  unfold trial at ok
  split at ok
  · exact certified_of h ok
  obtain ⟨F,i,j,k,l,hd,rfl⟩ := h
  exact (F.no_rejection (F.in_word hd) ok).elim

theorem scan_sound (h : Occurs V q) {L : List Quad} (hm : q ∈ L) {z : ℕ}
    (ok : scan L z) : Certified V q := by
  induction L generalizing z with
  | nil => contradiction
  | cons a L ih =>
    rw [scan,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hm with rfl|hm
    · exact trial_sound h ok.1
    exact ih hm ok.2

theorem Frame.candidate (F : Frame V) {i j k l : I} (hd : distinct i j k l)
    (hs : Sorted (F.face i j k l)) :
    let u := (F.wall i j,F.wall i k,F.wall j k)
    u ∈ sortedHeads ∧ F.wall i l ∈ after (varied u) ∧
    F.face i j k l ∈ lastCuts u (F.wall i l) := by
  obtain ⟨a,b,c,d,e,f⟩ := hd
  obtain ⟨_,head⟩ := F.head_check ⟨a,b,c,d,e,f⟩ hs
  obtain ⟨_,_,_,sd,se,sf⟩ := hs
  have h₁ := F.three (i:=i) (j:=j) (k:=l) (l:=k) ⟨a,d,e,b,c,f.symm⟩
  have h₂ := F.three (i:=i) (j:=k) (k:=l) (l:=j) ⟨b,d,f,a,c.symm,e.symm⟩
  have h₃ := F.three (i:=j) (j:=k) (k:=l) (l:=i) ⟨c,e,f,a.symm,b.symm,d.symm⟩
  refine ⟨head,List.mem_filter.mpr ⟨F.valid i l d,sd⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨F.wall j l,List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨F.valid j l e,se⟩,h₁⟩,
    List.mem_map.mpr ⟨F.wall k l,List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨F.valid k l f,sf⟩,by rw [h₂,h₃]; rfl⟩,rfl⟩⟩

def Passed (u : Head) : Prop :=
  ∀ d ∈ after (varied u), ∃ z, scan (lastCuts u d) z = true

theorem classify (all : ∀ u ∈ sortedHeads, Passed u) (h : Occurs V q) :
    Certified V q := by
  obtain ⟨p,hp⟩ := q.normalize
  apply certified_change (p := p)
  obtain ⟨F,i,j,k,l,hd,he⟩ := h.relabel p
  rw [← he] at hp ⊢
  obtain ⟨ht,hs,hm⟩ := F.candidate hd (sorted_of hp)
  obtain ⟨z,hz⟩ := all _ ht _ hs
  exact scan_sound ⟨F,i,j,k,l,hd,rfl⟩ hm hz

#print axioms classify
#print axioms scan_sound
#print axioms Frame.candidate
end Bounds811.Octet
