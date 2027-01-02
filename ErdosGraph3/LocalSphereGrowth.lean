import ErdosGraph3.LocalSphereInside
import ErdosGraph3.LocalMooreMarks

/-!
# Growth at a constrained radius

Each vertex has at least d neighbours in the next layer if
the minimum degree is d+k. Each vertex in the next layer
can receive at most k edges. Greedy independence in the last
layer gives the desired power of the minimum degree.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

theorem outward (g : Limit G p r) (f : Floor G S p) (a : Fit p r k i)
    (s : x ∈ S) (v : z ∈ shell G S x i) (m : Floor G S (d+k)) :
    d ≤ deg G (shell G S x (i+1)) z := by
  have b : near G S z ⊆ near G (disk G S x i) z ∪ near G (shell G S x (i+1)) z := by
    intro y u
    obtain ⟨t,e⟩ := mem_near.mp u
    by_cases n : y ∈ disk G S x i
    · exact mem_union_left _ (mem_near.mpr ⟨n,e⟩)
    exact mem_union_right _ (mem_near.mpr ⟨forward (boundary v) e t n,e⟩)
  have c := (card_le_card b).trans (card_union_le ..)
  have j := m _ (within s (boundary v))
  have l := inward g f a s v
  unfold deg at *
  omega

theorem growth (g : Limit G p r) (f : Floor G S p) (a : Fit p r k (i+1))
    (s : x ∈ S) (m : Floor G S (d+k)) :
    #(shell G S x i) * d ≤ #(shell G S x (i+1)) * k := by
  have b := sum_le_sum (s := shell G S x i) fun _ v =>
    outward g f (a.earlier (Nat.le_succ i)) s v m
  have t : shell G S x i ⊆ disk G S x (i+1) := boundary.trans old
  have c := sum_le_sum (s := shell G S x (i+1)) fun z u =>
    (Moore.degree_le_of_subset G t z).trans (inward g f a s u)
  rw [sum_const,smul_eq_mul,Moore.swap] at b
  rw [sum_const,smul_eq_mul] at c
  exact b.trans c

theorem volume (g : Limit G p r) (f : Floor G S p) (a : Fit p r k h)
    (s : x ∈ S) (m : Floor G S (d+k)) :
    d^h ≤ #(shell G S x h)*k^h := by
  induction h with
  | zero => simp [shell]
  | succ h ih =>
    have u := ih (a.earlier (Nat.le_succ h))
    calc
      _ = d^h * d := pow_succ _ _
      _ ≤ #(shell G S x h) * k^h * d := Nat.mul_le_mul_right _ u
      _ = #(shell G S x h) * d * k^h := by ring
      _ ≤ #(shell G S x (h+1)) * k * k^h :=
        Nat.mul_le_mul_right _ (growth g f a s m)
      _ = _ := by ring

theorem alpha (g : Limit G p r) (f : Floor G S p) (a : Fit p r k h)
    (s : S.Nonempty) (m : Floor G S (d+k)) (u : Limited Gᶜ S K) :
    d^h ≤ K * k^(h+1) := by
  obtain ⟨x,v⟩ := s
  have b := greedy (u.restrict (show shell G S x h ⊆ S from boundary.trans (within v)))
    fun z w => inside g f a v w
  exact (volume g f a v m).trans ((Nat.mul_le_mul_right _ b).trans_eq (by ring))

#print axioms outward
#print axioms growth
#print axioms volume
#print axioms alpha
end Bounds667.Sphere
