import ErdosGraph3.FiveShape
import ErdosGraph3.FiveCount
import Mathlib.Tactic.FinCases

/-!
# Reading a winning score as a permuted edge list

The model permits sampling the same vertex repeatedly. The label
at any position with distinct endpoints is the actual edge colour.
-/

namespace Bounds811.Five
open Finset
variable {V : Type*} {m d : ℕ} {c : V → V → C m}

def node (v : Slots V) : Pos → V
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2

def tint (l : Labels m) : Link → C m
  | (0,1) => l.1.1
  | (0,2) => l.1.2.1
  | (1,2) => l.1.2.2
  | (0,3) => l.2.1.1
  | (1,3) => l.2.1.2.1
  | (2,3) => l.2.1.2.2
  | (0,4) => l.2.2.1.1
  | (1,4) => l.2.2.1.2.1
  | (2,4) => l.2.2.1.2.2
  | _ => l.2.2.2

theorem Host.signal_le (k : Host) (l : Labels m) : k.signal l ≤ 1 := by
  rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  simp only [signal,read9,mark]
  split <;> decide

theorem Host.from_signal (k : Host) {l : Labels m} (win : k.signal l ≠ 0) :
    ∃ σ : Pos → Pos, Function.Injective σ ∧ Aligned σ ∧
      (k.edges.map (tint l ∘ relabel σ)).Nodup := by
  have e : k.signal l = if (k.edgeLists.map (List.map (tint l))).any
      (fun x => decide x.Nodup) then 1 else 0 := by
    rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
    unfold edgeLists
    rw [← options_map]
    rfl
  rw [e] at win
  split at win
  · rename_i p
    obtain ⟨t,mt,nt⟩ := List.any_eq_true.mp p
    obtain ⟨s,ms,eq⟩ := List.mem_map.mp mt
    obtain ⟨σ,inj,al,ord⟩ := k.orientations ms
    rw [decide_eq_true_eq,← eq] at nt
    refine ⟨σ,inj,al,?_⟩
    rw [← List.map_map]
    exact (ord.map _).nodup_iff.mpr nt
  · contradiction

variable [Fintype V]

private theorem reads_up (h : Balanced c d) (v : Slots V) (l : Labels m)
    (p : (model h).weight v l ≠ 0) (i j : Pos) (lt : i < j)
    (ne : node v i ≠ node v j) :
    tint l (i,j) = c (node v i) (node v j) := by
  rcases v with ⟨x,y,z,u,v⟩
  rcases l with ⟨⟨a,b,k⟩,⟨e,f,g⟩,⟨r,s,t⟩,j'⟩
  change paint c x y a * paint c x z b * paint c y z k *
    (paint c x u e * paint c y u f * paint c z u g) *
    (paint c x v r * paint c y v s * paint c z v t) * paint c u v j' ≠ 0 at p
  simp only [ne_eq,mul_eq_zero,not_or] at p
  obtain ⟨⟨⟨⟨⟨pa,pb⟩,pk⟩,⟨⟨pe,pf⟩,pg⟩⟩,⟨⟨pr,ps⟩,pt⟩⟩,pj⟩ := p
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact absurd lt (by decide)) |
    (symm; apply Or.resolve_left _ ne; apply paint_spec; assumption)

theorem reads (h : Balanced c d) (v : Slots V) (l : Labels m)
    (p : (model h).weight v l ≠ 0) (i j : Pos) (ne : node v i ≠ node v j) :
    tint l (ordered i j) = c (node v i) (node v j) := by
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg (node v) e)) with lt|lt
  · rw [ordered,min_eq_left lt.le,max_eq_right lt.le]
    exact reads_up h v l p _ _ lt ne
  · rw [ordered,min_eq_right lt.le,max_eq_left lt.le,h.symm]
    exact reads_up h v l p _ _ lt ne.symm

#print axioms Host.from_signal
#print axioms reads
end Bounds811.Five
