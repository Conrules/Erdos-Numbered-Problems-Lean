import ErdosGraph3.SkewBalanceExtend

/-!
# Counting red pairs in a set of vertices

Each red pair contributes twice to the sum of the degrees.
-/

noncomputable section
namespace Bounds563.Balance
open Finset SimpleGraph Real Bounds563.Entropy RamseyGaps.Local
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {B S X Y E : Finset V} {T : Finset (Finset V)}
  {x y : V} {m n k b d : ℕ} {α p q c : ℝ}

lemma incidence (T : Finset (Finset V)) (i : x ∈ S) :
    #(near (red T) x S) = #((T ∩ S.powersetCard 2).filter fun E => x ∈ E) := by
  apply card_bij (fun y _ => ({x,y} : Finset V))
  · intro y j
    obtain ⟨a,b⟩ := mem_near.mp j
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨b.2,mem_powersetCard.mpr
      ⟨insert_subset i (singleton_subset_iff.mpr a),card_pair b.1⟩⟩,by simp⟩
  · intro y j z _ e
    have q : y ∈ ({x,z}:Finset V) := by rw [←e];simp
    simpa [(mem_near.mp j).2.ne.symm] using q
  intro E j
  obtain ⟨r,l⟩ := mem_filter.mp j
  obtain ⟨a,b⟩ := mem_inter.mp r
  obtain ⟨u,h,v,g,n,rfl⟩ := pair_rep b
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · exact ⟨v,mem_near.mpr ⟨g,n,a⟩,rfl⟩
  exact ⟨u,mem_near.mpr ⟨h,n.symm,by rw [pair_comm];exact a⟩,pair_comm _ _⟩

theorem red_mass (T : Finset (Finset V)) (S : Finset V) :
    mass (red T) S = 2 * (#(T ∩ S.powersetCard 2):ℝ) := by
  let L := T ∩ S.powersetCard 2
  have f (x : V) (i : x ∈ S) :
      (#(near (red T) x S):ℝ) = ∑ E ∈ L, if x ∈ E then (1:ℝ) else 0 := by
    rw [incidence T i,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have g (E : Finset V) (i : E ∈ L) :
      (∑ x ∈ S, if x ∈ E then (1:ℝ) else 0) = 2 := by
    obtain ⟨j,r⟩ := mem_powersetCard.mp (mem_inter.mp i).2
    have w : S.filter (· ∈ E) = E := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨j h,h⟩⟩
    rw [←sum_filter,w,sum_const,nsmul_eq_mul,mul_one,r,Nat.cast_ofNat]
  rw [mass,arcs,sum_congr rfl f,sum_comm,sum_congr rfl g,sum_const,nsmul_eq_mul,mul_comm]
#print axioms incidence
#print axioms red_mass
end Bounds563.Balance
