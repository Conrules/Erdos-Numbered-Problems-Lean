import ErdosGraph3.CubeDenseUniform

/-!
# The missing degree of the lifted graph

Each of the m active directions is missing with probability
one quarter. At a fixed word, the missing directions are all
members of one residue class among the first m directions.
Their count rounds m/4 either down or up.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

def lineSet (n m : ℕ) (c : Fin 4) := (active n m).filter fun i => c = lane i

theorem holes_eq (m : ℕ) (x : Finset (Fin n)) :
    holes (liftRule n m) x = (lineSet n m (shade m x)).card := by
  apply congrArg Finset.card
  ext i
  simp only [lineSet,active,mem_filter,lost,mem_univ,true_and]

theorem degree_sum (m : ℕ) (x : Finset (Fin n)) :
    (holes (liftRule n m) x : ℝ) =
      ∑ i ∈ active n m, (oneBit (walk m x) (lane i) : ℝ) := by
  rw [holes_eq,lineSet]
  unfold shade oneBit
  simp only [apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one]

theorem lift_mean (hn : 3 ≤ n) (h : m ≤ n) : mean (liftRule n m) = (m:ℝ)/4 := by
  unfold mean
  simp_rw [degree_sum]
  rw [mean_sum (active n m) (fun i x => (oneBit (walk m x) (lane i) : ℝ))]
  simp only [uniform_lane hn,sum_const,nsmul_eq_mul,active_card h]
  ring

theorem line_card (h : m ≤ n) (c : Fin 4) :
    (lineSet n m c).card = (m+3-c.val)/4 := by
  have e : (lineSet n m c).image (fun i => i.val / 4) = range ((m+3-c.val)/4) := by
    ext t
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨a,b⟩ := mem_filter.mp hi
      have v := (mem_filter.mp a).2
      have r : c.val = i.val % 4 := congrArg Fin.val b
      omega
    intro l
    let i : Fin n := ⟨4*t + c.val,by omega⟩
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,?_⟩
    · dsimp [i]
      omega
    · apply Fin.ext
      dsimp [lane,i]
      omega
    dsimp [i]
    omega
  have a : Set.InjOn (fun i : Fin n => i.val / 4) ↑(lineSet n m c) := by
    intro i hi j hj r
    change i.val / 4 = j.val / 4 at r
    have v : c.val = i.val % 4 := congrArg Fin.val (mem_filter.mp hi).2
    have w : c.val = j.val % 4 := congrArg Fin.val (mem_filter.mp hj).2
    apply Fin.ext
    omega
  rw [← card_image_of_injOn a,e,card_range]

theorem lift_rounded (h : m ≤ n) : rounded (m/4) (liftRule n m) := by
  intro x
  rw [holes_eq,line_card h]
  omega

theorem graph_edges (hn : 3 ≤ n) (h : m ≤ n) :
    2 * ((graph n m).edgeSet.ncard : ℝ) = (2:ℝ)^n * (n-(m:ℝ)/4) := by
  rw [edge_exact (graph_sub _ _),graph_rule,lift_mean hn h]

theorem graph_squares (hn : 3 ≤ n) (h : m ≤ n) :
    8 * (squareCount (graph n m) : ℝ) = (2:ℝ)^n * bound n (m/4) ((m:ℝ)/4) := by
  apply (equality (graph_sub n m) (slope_pos (by omega) (by omega)) (graph_edges hn h).ge).mpr
  rw [graph_rule]
  exact ⟨graph_edges hn h,lift_rounded h,consistent _ _⟩

end Dense

#print axioms Dense.lift_mean
#print axioms Dense.line_card
#print axioms Dense.graph_edges
#print axioms Dense.graph_squares
end Bounds86
