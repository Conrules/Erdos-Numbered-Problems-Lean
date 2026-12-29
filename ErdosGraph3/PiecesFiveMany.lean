import ErdosGraph3.PiecesFiveCost

/-!
# Using a blue clique on the partner set

Peel the outer target again with threshold corresponding to
F/4 local sites. The second core is placed on a blue clique
entirely formed of partners. Clearing their images and red
neighbours costs at most three sites per core vertex.
-/

noncomputable section
namespace Bounds568.Five
open Finset SimpleGraph Real Bounds567
open Bounds567.Packing Bounds567.Packing.Rare
open scoped Classical

variable {V : Type} {W : Type*} {R : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V}
  {N c m F D t d : ℕ} {β : ℝ}
variable [Fintype V] [Fintype W] [DecidableRel H.Adj]

omit [Fintype V] [DecidableRel H.Adj] in
lemma outside [Nonempty V] (size : 16*#T ≤ F) (order : F ≤ 4*#B)
    (red : ∀ y ∈ B, deg R B y ≤ D) :
    Fits H R (T \ retained H T (F/4) D) B := by
  have u : #(T \ retained H T (F/4) D) ≤ #T := card_le_card sdiff_subset
  apply extend_retained red (by omega)
  have emp : retained H (T \ retained H T (F/4) D) (#B) D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨s,t⟩ := mem_inter.mp hz
    obtain ⟨a,b⟩ := mem_sdiff.mp s
    have e := (mem_filter.mp t).2
    exact b (mem_inter.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
  rw [emp]
  exact ⟨fun _ => Classical.arbitrary V,by simp⟩

theorem many (q : Quadratic H5 c) (eq : Fintype.card V = N)
    (no : ¬H5 ⊑ R) (count : #H.edgeFinset ≤ m) (sz : 16*#T ≤ F)
    (low : load R x ≤ 8*N) (fx : deg R A x = F) (fp : 0 < F)
    (large : β ≤ #(partners R A x))
    (price : 65536*(c:ℝ)*m^2*N ≤ β*(F:ℝ)^3) : Fits H R T A := by
  let _ : Nonempty V := ⟨x⟩
  rcases T.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => x,by simp⟩
  obtain ⟨B,b,half,D,mom,red⟩ := local_cut eq low (near R A x)
    (fun _ hy => (mem_near.mp hy).2) fx fp
  let E := retained H T (F/4) D
  have v : #E*F ≤ 48*m*D := by
    have t := card_pos.mpr ne
    have r : F ≤ 8*(F/4) := by omega
    have z : #E*(F/4) ≤ 6*m*D := retained_size count T (F/4) D
    linarith only [Nat.mul_le_mul_left (#E) r,z]
  have p : c*(#E)^2 ≤ #(partners R A x) := by
    exact_mod_cast (inner_size fp mom v price).trans large
  obtain ⟨I,si,fit,C,cb,lost,cross⟩ := clear b ((q.supply no H univ).small p)
  have e : #E ≤ #T := card_le_card inter_subset_left
  apply glue si (cb.trans (b.trans near_subset)) cross fit
  exact outside sz (by omega) (fun y hy => (deg_mono R cb y).trans (red y (cb hy)))

#print axioms outside
#print axioms many
end Bounds568.Five
