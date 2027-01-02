import ErdosGraph3.InducedWideCenter

/-!
# A logarithmic number of growth steps

Use blocks of t steps in the irregular Moore bound. If a graph on
at most 2^(a+1)t vertices has no cycles up to length 2(a+1)t,
its number of edges exceeds its order by at most 2^a.
-/

noncomputable section
namespace Bounds614.Wide
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Window

open Bounds667.Growth (avg avg_two odd_girth mass_avg mass_eq)

lemma series_bound {b : ℝ} (h : 2 ≤ b) (w : 1 ≤ (b-2)*t) (a : ℕ) :
    (t:ℝ)*2^a ≤ ∑ i ∈ range ((a+1)*t), (b-1)^i := by
  have p := one_add_mul_le_pow (show -2 ≤ b-2 by linarith) t
  rw [show 1+(b-2) = b-1 by ring] at p
  have u : 2 ≤ (b-1)^t := by linarith
  have v : (2:ℝ)^a ≤ (b-1)^(a*t) := by
    rw [mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) u a
  rw [add_mul,one_mul,sum_range_add]
  have z : 0 ≤ ∑ i ∈ range (a*t), (b-1)^i :=
    sum_nonneg fun _ _ => pow_nonneg (by linarith) _
  apply le_add_of_nonneg_of_le z
  have e := sum_le_sum (s:=range t) fun i _ => v.trans
    (pow_le_pow_right₀ (show 1 ≤ b-1 by linarith) (Nat.le_add_right (a*t) i))
  simpa only [sum_const,card_range,nsmul_eq_mul] using e

theorem excess_power (h : Sparse G S (2*((a+1)*t))) (f : Floor G S 2) (i : S.Nonempty)
    (u : #S ≤ 2*2^a*t) : #(edges G S) ≤ #S+2^a := by
  let b := avg G S
  have q : 2 ≤ b := avg_two f i
  have e : (0:ℝ) < #S := by exact_mod_cast card_pos.mpr i
  have j : (#S:ℝ) ≤ 2*2^a*t := by exact_mod_cast u
  by_contra! v
  have g : (#S:ℝ)+2^a < #(edges G S) := by exact_mod_cast v
  have d : (#S:ℝ)*(b-2) = 2*((#(edges G S):ℝ)-#S) := by
    unfold b
    rw [mul_sub,mass_avg G i,mass_eq]
    ring
  have w : 1 ≤ (b-2)*t := by
    apply le_of_mul_le_mul_left _ e
    rw [←mul_assoc,d]
    linarith only [j,mul_le_mul_of_nonneg_right g.le (Nat.cast_nonneg (α:=ℝ) t)]
  have p := series_bound q w a
  have r := odd_girth h f i (le_refl _)
  have s : 0 ≤ ∑ j ∈ range ((a+1)*t), (b-1)^j :=
    sum_nonneg (fun _ _ => pow_nonneg (by linarith) _)
  change 1 + b * (∑ j ∈ range ((a+1)*t), (b-1)^j) ≤ (#S:ℝ) at r
  linarith only [j,p,r,mul_le_mul_of_nonneg_right q s]

theorem excess_all {S : Finset V} (h : Sparse G S (2*((a+1)*t)))
    (u : #S ≤ 2*2^a*t) : #(edges G S) ≤ #S+2^a := by
  rcases S.eq_empty_or_nonempty with b|i
  · have d := capacity G S
    rw [b,card_empty,show Nat.choose 0 2 = 0 by decide] at d
    rw [b]
    exact d.trans (Nat.zero_le _)
  by_cases f : Floor G S 2
  · exact excess_power h f i u
  unfold Floor at f
  push Not at f
  obtain ⟨x,j,l⟩ := f
  have v := card_erase_add_one j
  have e := Bounds667.remove G j
  have b : Sparse G (S.erase x) (2*((a+1)*t)) := fun _ z => h (z.trans (erase_subset _ _))
  have y := excess_all b (by omega)
  omega
termination_by #S
decreasing_by exact card_erase_lt_of_mem j

#print axioms series_bound
#print axioms excess_power
#print axioms excess_all
end Bounds614.Wide
