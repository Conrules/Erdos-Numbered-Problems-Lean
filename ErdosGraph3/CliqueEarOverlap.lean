import ErdosGraph3.CliqueEarCheap

/-!
# Choosing opposite pivots with overlapping costs

Among the crossings of two sets of size at least fifteen,
one endpoint has at least eight neighbours in the other
set in its own colour. For cliques this saves at least
eight vertices in the combined closed neighbourhoods.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma eight (C : SimpleGraph W) (a : 15 ≤ #X) (b : 15 ≤ #Y) :
    (∃ x ∈ X, 8 ≤ #(ball C Y x)) ∨ (∃ y ∈ Y, 8 ≤ #(ball Cᶜ X y)) := by
  by_contra! h
  have z : #X*#Y ≤ ∑ v ∈ X, (#(ball C Y v) + #(ball Cᶜ Y v)) := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun v _ => (complement C Y v).ge.trans
      (Nat.add_le_add_left (card_le_card (near_sub Cᶜ Y v)) _)
  have l : ∑ v ∈ X, #(ball C Y v) ≤ #X*7 := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := X) (g := fun _ => 7) fun v j => Nat.le_of_lt_succ (h.1 v j))
  have m : ∑ v ∈ Y, #(ball Cᶜ X v) ≤ #Y*7 := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := Y) (g := fun _ => 7) fun v j => Nat.le_of_lt_succ (h.2 v j))
  rw [sum_add_distrib,total Cᶜ] at z
  nlinarith only [z,l,m,a,b,Nat.mul_le_mul_left (#X) b,Nat.mul_le_mul_left (#Y) a]

lemma inside_ball (i : X ⊆ S) (c : C.IsClique (X : Set W)) (a : v ∈ X) :
    X ⊆ ball C S v :=
  fun _ b => mem_ball.mpr ⟨i b,fun e => e.2 (c a b e.1)⟩

lemma overlap (i : X ⊆ S) (j : Y ⊆ S) (c : C.IsClique (X : Set W))
    (z : Cᶜ.IsClique (Y : Set W)) (a : 15 ≤ #X) (b : 15 ≤ #Y) :
    ∃ x ∈ X, ∃ y ∈ Y, 8 ≤ #(ball C S x ∩ ball Cᶜ S y) := by
  rcases eight C a b with ⟨x,u,t⟩|⟨y,v,t⟩
  · obtain ⟨y,v⟩ := card_pos.mp (show 0 < #Y by omega)
    refine ⟨x,u,y,v,t.trans (card_le_card ?_)⟩
    intro r w
    obtain ⟨l,m⟩ := mem_ball.mp w
    exact mem_inter.mpr ⟨mem_ball.mpr ⟨j l,m⟩,inside_ball j z v l⟩
  obtain ⟨x,u⟩ := card_pos.mp (show 0 < #X by omega)
  refine ⟨x,u,y,v,t.trans (card_le_card ?_)⟩
  intro r w
  obtain ⟨l,m⟩ := mem_ball.mp w
  exact mem_inter.mpr ⟨inside_ball i c u l,mem_ball.mpr ⟨i l,m⟩⟩

#print axioms eight
#print axioms inside_ball
#print axioms overlap
end Bounds545.Ear
