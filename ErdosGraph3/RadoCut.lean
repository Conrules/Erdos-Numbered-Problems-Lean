import ErdosGraph3.RadoSets

/-!
# A cut estimate with a shortfall in the independent side

Let the independence number be at most k. Put r = k - |A|, for an
independent set A. Among any other vertices R, at most r(r+2) have
no neighbour in A. At most 2(r+1) have a specified a as their only
neighbour in A. Summing these estimates gives

  2 |R| ≤ edges(R,A) + 2k + 2(k+1)r.

At r = 0 this is the private-neighbour argument of Ihringer,
Rajendraprasad and Weinert (arXiv:1707.09556, Lemma 3.3). We need
all shortfalls, for arbitrary subsets of the remaining vertices.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A R : Finset V} {k : ℕ}

def silent (G : V → V → Prop) (R A : Finset V) := R.filter (fun y => degree G y A = 0)
def uniqueTo (G : V → V → Prop) (R A : Finset V) (a : V) :=
  R.filter (fun y => rim G y A = {a})

theorem Limited.silent_limit (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R) :
    Limited G (k - #A) (silent G R A) := by
  refine ⟨h.free, ?_⟩
  intro t ht it
  have tr : t ⊆ R := ht.trans (filter_subset ..)
  have no : ∀ y ∈ t, ∀ x ∈ A, ¬ Touch G y x := by
    intro y hy x hx e
    have he : #(rim G y A) = 0 := (mem_filter.mp (ht hy)).2
    exact (card_pos.mpr ⟨x,in_rim.mpr ⟨hx,e⟩⟩).ne' he
  have b := h.enlarge sub (tr.trans rs) (dis.mono_right tr) ia it no
  omega

theorem Limited.unique_limit (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    {a : V} (ha : a ∈ A) :
    #(uniqueTo G R A a) ≤ 2 * (k - #A+1) := by
  let Z := uniqueTo G R A a
  have about : ∀ y ∈ Z, Touch G a y := by
    intro y hy
    have e : rim G y A = {a} := (mem_filter.mp hy).2
    have p : a ∈ rim G y A := e.symm ▸ mem_singleton_self a
    exact (in_rim.mp p).2.symm
  obtain ⟨U,W,e,t,u,w⟩ := split_neighbours h.free a about
  have half : ∀ Y ⊆ Z, Independent G Y → #Y ≤ k - #A+1 := by
    intro Y fy yi
    have yr : Y ⊆ R := fy.trans (filter_subset ..)
    have no : ∀ y ∈ Y, ∀ x ∈ A.erase a, ¬ Touch G y x := by
      intro y hy x hx adj
      have ht : x ∈ rim G y A := in_rim.mpr ⟨(mem_erase.mp hx).2,adj⟩
      rw [(mem_filter.mp (fy hy)).2] at ht
      exact (mem_erase.mp hx).1 (mem_singleton.mp ht)
    have del := erase_subset a A
    have ind : Independent G (A.erase a) :=
      fun _ hs _ ht => ia _ (del hs) _ (del ht)
    have b := h.enlarge (del.trans sub) (yr.trans rs) (dis.mono del yr) ind yi no
    have c := card_erase_add_one ha
    omega
  have hsub : U ∪ W ⊆ Z := e.subset
  have i := half U (union_subset_iff.mp hsub).1 u
  have j := half W (union_subset_iff.mp hsub).2 w
  change #Z ≤ _
  rw [← e,card_union_of_disjoint t]
  omega

theorem Limited.only_one (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R) :
    #{y ∈ R | degree G y A = 1} ≤ #A * (2 * (k - #A+1)) := by
  have all : {y ∈ R | degree G y A = 1} ⊆ A.biUnion (uniqueTo G R A) := by
    intro y hy
    obtain ⟨yr,d⟩ := mem_filter.mp hy
    obtain ⟨a,ha⟩ := card_eq_one.mp d
    have ar : a ∈ rim G y A := ha.symm ▸ mem_singleton_self a
    exact mem_biUnion.mpr ⟨a,(in_rim.mp ar).1,mem_filter.mpr ⟨yr,ha⟩⟩
  apply le_trans ((card_le_card all).trans card_biUnion_le)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
    sum_le_sum (s := A) (fun _ ha => h.unique_limit sub ia rs dis ha)

theorem count_low_degrees (G : V → V → Prop) (R A : Finset V) :
    2 * #R ≤ edges G R A + 2 * #(silent G R A) + #{y ∈ R | degree G y A = 1} := by
  have b : ∀ y, 2 ≤ degree G y A + 2 * (if degree G y A = 0 then 1 else 0)
      + (if degree G y A = 1 then 1 else 0) := by
    intro y
    split_ifs <;> omega
  have c := sum_le_sum (s := R) fun y _ => b y
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm #R,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_boole,sum_boole] at c
  simpa only [Nat.cast_id,silent,edges] using c

theorem Limited.cut (h : Limited G k s)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R) :
    2 * #R ≤ edges G R A + 2*k + 2*(k+1)*(k - #A) := by
  have a := (h.silent_limit sub ia rs dis).order
  have b := h.only_one sub ia rs dis
  have e : k - #A + #A = k := Nat.sub_add_cancel (h.cap _ sub ia)
  have eq := congrArg (fun z => 2*(k - #A+1)*z) e
  nlinarith only [a,b,eq,count_low_degrees G R A]

#print axioms Limited.cut
end Bounds112
