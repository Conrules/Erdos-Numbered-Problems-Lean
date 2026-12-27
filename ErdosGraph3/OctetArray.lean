import ErdosGraph3.OctetDouble

/-!
# Rainbow two-row subarrays from perfect matchings

The two entries in a column give one unordered pair of colours.
An edge in a perfect matching has a witnessing column. Different
edges cannot share a witness. The selected columns use each of
the eight colours exactly once.
-/

namespace Bounds811.Octet
open Finset
open SimpleGraph
open scoped Classical

variable {V : Type*} {a b : V → I} {U : Finset V}

def entry (a b : V → I) (z : V) (e : Bool) : I := if e then a z else b z

def UsesAll (a b : V → I) (Z : Finset V) : Prop :=
  Function.Bijective (fun p : Z × Bool => entry a b p.1 p.2)

def Rainbow (a b : V → I) (U : Finset V) : Prop :=
  ∃ Z ⊆ U, #Z = 4 ∧ UsesAll a b Z

def shadow (a b : V → I) (U : Finset V) : SimpleGraph I where
  Adj x y := x ≠ y ∧ ∃ z ∈ U, s(a z,b z) = s(x,y)
  symm := by
    constructor
    rintro x y ⟨ne,z,hz,h⟩
    exact ⟨ne.symm,z,hz,h.trans Sym2.eq_swap⟩
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

theorem joins_shadow (a b : V → I) (U : Finset V) : Joins (shadow a b U) a b U :=
  fun z hz hn => ⟨hn,z,hz,rfl⟩

private theorem entry_pair (a b : V → I) (z : V) (e : Bool) :
    s(entry a b z e,entry a b z (!e)) = s(a z,b z) := by
  cases e
  · exact Sym2.eq_swap
  · rfl

theorem from_perfect {P : (shadow a b U).Subgraph} (hp : P.IsPerfectMatching) :
    Rainbow a b U := by
  obtain ⟨j,a₀,_⟩ := Subgraph.isPerfectMatching_iff.mp hp 0
  obtain ⟨z₀,_,_⟩ := (P.adj_sub a₀).2
  have pick : ∀ e : Sym2 I, ∃ z, e ∈ P.edgeSet → z ∈ U ∧ s(a z,b z) = e := by
    intro e
    by_cases he : e ∈ P.edgeSet
    · induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨z,hz⟩ := (P.adj_sub (Subgraph.mem_edgeSet.mp he)).2
        exact ⟨z,fun _ => hz⟩
    · exact ⟨z₀,fun h => (he h).elim⟩
  choose g hg using pick
  let Z := U.filter (fun z => P.Adj (a z) (b z) ∧ g s(a z,b z) = z)
  have spec : ∀ z ∈ Z, P.Adj (a z) (b z) ∧ g s(a z,b z) = z :=
    fun _ h => (mem_filter.mp h).2
  have adj (z : V) (hz : z ∈ Z) (e : Bool) :
      P.Adj (entry a b z e) (entry a b z (!e)) := by
    rw [← Subgraph.mem_edgeSet,entry_pair]
    exact (spec z hz).1
  have inj : Function.Injective (fun p : Z × Bool => entry a b p.1 p.2) := by
    rintro ⟨⟨z,hz⟩,e⟩ ⟨⟨w,hw⟩,f⟩ eq
    change entry a b z e = entry a b w f at eq
    have first := adj z hz e
    rw [eq] at first
    have other := hp.1.eq_of_adj_left first (adj w hw f)
    have zw : z = w := by
      have d : s(a z,b z) = s(a w,b w) := by
        rw [← entry_pair a b z e,← entry_pair a b w f,eq,other]
      exact (spec z hz).2.symm.trans ((congrArg g d).trans (spec w hw).2)
    subst w
    have ef : e = f := by
      have h := (P.adj_sub (spec z hz).1).ne
      cases e <;> cases f
      · rfl
      · exact (h eq.symm).elim
      · exact (h eq).elim
      · rfl
    subst f
    rfl
  have sur : Function.Surjective (fun p : Z × Bool => entry a b p.1 p.2) := by
    intro i
    obtain ⟨k,ad,_⟩ := Subgraph.isPerfectMatching_iff.mp hp i
    let z := g s(i,k)
    obtain ⟨l,e⟩ := hg s(i,k) (Subgraph.mem_edgeSet.mpr ad)
    have hz : z ∈ Z := by
      refine mem_filter.mpr ⟨l,?_,?_⟩
      · rw [← Subgraph.mem_edgeSet,e]
        exact ad
      · rw [e]
    have hi : i ∈ s(a z,b z) := e.symm ▸ Sym2.mem_mk_left i k
    rcases Sym2.mem_iff.mp hi with h | h
    · exact ⟨(⟨z,hz⟩,true),h.symm⟩
    · exact ⟨(⟨z,hz⟩,false),h.symm⟩
  have bij := And.intro inj sur
  have size := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] at size
  exact ⟨Z,filter_subset _ _,by omega,bij⟩

#print axioms from_perfect
end Bounds811.Octet
