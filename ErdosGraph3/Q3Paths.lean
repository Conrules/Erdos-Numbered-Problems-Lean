import ErdosGraph3.Q3Split

/-!
# Two counts of the three-edge paths

With no four- or six-cycle each pair of endpoints supports at most one
three-edge path. Counting instead from the middle edge gives a product
of the two excess degrees.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

lemma one_path (h : NoSix E A B) (f : NoFour E A B) (hp : p ∈ A ×ˢ B) :
    #(through E A B p) ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨u,v⟩ hq ⟨w,z⟩ hr
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨m,x,y,j,k⟩ := mem_through.mp hq
  obtain ⟨m',_,_,j',k'⟩ := mem_through.mp hr
  obtain ⟨au,bv,e⟩ := mem_grid.mp m
  obtain ⟨aw,bz,e'⟩ := mem_grid.mp m'
  rcases h p hp _ hq _ hr with uw | vz
  · change u = w at uw
    subst w
    have eq : v = z := by
      by_contra ne
      exact f _ a _ au _ bv _ bz x ne j j' e e'
    rw [eq]
  · change v = z at vz
    subst z
    have eq : u = w := by
      by_contra ne
      exact f _ au _ aw _ b _ bv ne y k e k' e'
    rw [eq]

lemma few_paths (h : NoSix E A B) (f : NoFour E A B) :
    paths E A B ≤ #A * #B := by
  have b : paths E A B ≤ ∑ _p ∈ A ×ˢ B, 1 := sum_le_sum fun _ hp => one_path h f hp
  simpa using b

def weight (E : V → V → Prop) (A B : Finset V) (q : V × V) : ℕ :=
  (#(col E A q.2) - 1) * (#(row E B q.1) - 1)

lemma across_count (hq : q ∈ grid E A B) :
    #((A ×ˢ B).filter (fun p => across E p q)) = weight E A B q := by
  obtain ⟨u,v,e⟩ := mem_grid.mp hq
  have s : (A ×ˢ B).filter (fun p => across E p q) =
      ((col E A q.2).erase q.1) ×ˢ ((row E B q.1).erase q.2) := by
    ext p
    rw [mem_filter]
    simp only [mem_filter,mem_product,mem_erase,col,row,across]
    tauto
  have i : q.1 ∈ col E A q.2 := mem_filter.mpr ⟨u,e⟩
  have j : q.2 ∈ row E B q.1 := mem_filter.mpr ⟨v,e⟩
  rw [s,card_product,card_erase_of_mem i,card_erase_of_mem j,weight]

theorem path_sum (E : V → V → Prop) (A B : Finset V) :
    paths E A B = ∑ q ∈ grid E A B, weight E A B q := by
  calc
    _ = ∑ p ∈ A ×ˢ B, ∑ q ∈ grid E A B, if across E p q then 1 else (0:ℕ) := by
      simp [paths,through]
    _ = ∑ q ∈ grid E A B, ∑ p ∈ A ×ˢ B, if across E p q then 1 else (0:ℕ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      rw [← across_count hq]
      simp

#print axioms few_paths
#print axioms path_sum
end Bounds567.Cube
