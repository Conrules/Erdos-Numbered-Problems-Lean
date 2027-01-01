import ErdosGraph3.ChromaStableSurplus

/-!
# How many vertices must disappear when the palette shrinks?

Compare the degree sums of two nested critical sets.
The edges from discarded vertices into the new set
count towards both degree sums in the old set. Only
edges within the discarded set can reduce this saving.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

open Separator

lemma cost (u : Critical G S k) (l : links G S S ≤ #S*(k+a))
    (e : T ⊆ S) (g : Critical G T (k-q)) (p : q ≤ k) :
    #(S \ T) * (k+1) ≤ #(S \ T)*#(S \ T) + #S*a + #T*q := by
  have x := charge u (show S \ T ⊆ S from sdiff_subset)
  have y := charge g le_rfl
  have d := Nat.add_le_add_right y (#T*q)
  rw [←mul_add,Nat.sub_add_cancel p] at d
  have b := local_cap G (S \ T)
  have s := split_links G e S
  have t := split_links G e T
  have v := split_links G e (S \ T)
  rw [flip G T S] at s
  rw [flip G T (S \ T),flip G S (S \ T)] at v
  have w := congrArg (· * k) (card_sdiff_add_card_eq_card e)
  linarith only [x,d,b,s,t,v,w,l]

lemma drop (u : Critical G S k) (l : links G S S ≤ #S*(k+a))
    (e : T ⊆ S) (g : Critical G T (k-q)) (p : q ≤ k)
    (y : #T+(r+1)*q ≤ #S) (i : #S*a ≤ q*z) (j : 0 < q)
    (w : #S+(r+2)*z < (r+1)*k) (f : z ≤ k) :
    #T + z < #S := by
  have h := cost u l e g p
  have b := card_sdiff_add_card_eq_card e
  have d : (r+1)*q ≤ #(S \ T) := by omega
  by_contra! t
  have c : #(S \ T) ≤ z := by omega
  have h1 := Nat.mul_le_mul_right (k-z) d
  have h2 := Nat.mul_le_mul_left #(S \ T) c
  have h3 := Nat.mul_lt_mul_of_pos_right w j
  have h4 := Nat.mul_le_mul_right q (card_le_card e)
  have h5 := congrArg (· * ((r+1)*q)) (Nat.sub_add_cancel f)
  have h6 := congrArg (· * #(S \ T)) (Nat.sub_add_cancel f)
  linarith only [h,h1,h2,h3,h4,h5,h6,i,Nat.zero_le #(S \ T)]

#print axioms cost
#print axioms drop
end Bounds87.Stable
