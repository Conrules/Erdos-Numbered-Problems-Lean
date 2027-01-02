import ErdosGraph3.InducedTransitionBlock

/-!
# A relative bound from the absence of short cycles

Use blocks of t steps in the irregular Moore bound. For fewer
than 2^r vertices, absence of cycles up to length 2(r+1)t
leaves excess at most one edge per 2t vertices.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds614.Balls (minimum omitted)
variable {R W : Finset V}

open Bounds667.Growth (avg avg_two odd_girth mass_avg mass_eq)

lemma rate_floor (h : Sparse G S (2*((r+1)*t))) (f : Floor G S 2)
    (i : S.Nonempty) (n : #S < 2^r) (u : 0 < t) :
    2*t*#(edges G S) ≤ (2*t+1)*#S := by
  let b := avg G S
  have q : 2 ≤ b := avg_two f i
  have e : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr i
  have j : (#S:ℝ) < 2^r := by exact_mod_cast n
  by_contra! v
  have g : (2*(t:ℝ)+1)*#S < 2*t*#(edges G S) := by exact_mod_cast v
  have d : (#S:ℝ)*(b-2) = 2*((#(edges G S):ℝ)-#S) := by
    unfold b
    rw [mul_sub,mass_avg G i,mass_eq]
    ring
  have w : 1 ≤ (b-2)*t := by
    apply le_of_mul_le_mul_left _ e
    rw [←mul_assoc,d]
    linarith only [g]
  have p := Wide.series_bound q w r
  have a := odd_girth h f i (le_refl _)
  have s : 0 ≤ ∑ j ∈ range ((r+1)*t), (b-1)^j :=
    sum_nonneg (fun _ _ => pow_nonneg (by linarith) _)
  change 1 + b * (∑ j ∈ range ((r+1)*t), (b-1)^j) ≤ (#S:ℝ) at a
  have m : (1:ℝ) ≤ t := by exact_mod_cast u
  have y := mul_le_mul_of_nonneg_right m (by positivity : (0:ℝ) ≤ 2^r)
  linarith only [j,p,a,y,s,mul_le_mul_of_nonneg_right q s]

theorem rate {S : Finset V} (h : Sparse G S (2*((r+1)*t))) (n : #S < 2^r) (u : 0 < t) :
    2*t*#(edges G S) ≤ (2*t+1)*#S := by
  rcases S.eq_empty_or_nonempty with b|i
  · have d := capacity G S
    rw [b,card_empty,show Nat.choose 0 2 = 0 by decide] at d
    rw [b]
    simp [Nat.eq_zero_of_le_zero d]
  by_cases f : Floor G S 2
  · exact rate_floor h f i n u
  unfold Floor at f
  push Not at f
  obtain ⟨x,j,l⟩ := f
  have v := card_erase_add_one j
  have e := Bounds667.remove G j
  have b : Sparse G (S.erase x) (2*((r+1)*t)) := fun _ z => h (z.trans (erase_subset _ _))
  have y := rate b (by omega) u
  have w := Nat.mul_le_mul_left (2*t)
    (show #(edges G S) ≤ #(edges G (S.erase x))+1 by omega)
  rw [mul_add,mul_one] at w
  rw [← v,mul_add,mul_one]
  omega
termination_by #S
decreasing_by exact card_erase_lt_of_mem j

#print axioms rate_floor
#print axioms rate
end Bounds614.Scale
