import ErdosGraph3.RainbowBarrier

/-!
# The colour graph of a pair of poles

Each common middle vertex supplies an unordered pair of colours.
In a perfect matching, the chosen witnesses are necessarily distinct.
The bijection below labels the two edges at each selected vertex.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {x y : V} {d : ℕ}

structure Balanced (c : V → V → A) (d : ℕ) : Prop where
  symm : ∀ x y, c x y = c y x
  degree : ∀ x a, #{z | x ≠ z ∧ c x z = a} = d

def leg (c : V → V → A) (x y z : V) (b : Bool) : A :=
  if b then c x z else c y z

def RainbowAt (c : V → V → A) (x y : V) : Prop :=
  x ≠ y ∧ ∃ Z : Finset V, #Z*2 = Fintype.card A ∧
    (∀ z ∈ Z, x ≠ z ∧ y ≠ z) ∧
    Function.Bijective (fun p : Z × Bool => leg c x y p.1 p.2)

def Realizes (c : V → V → A) (x y : V) (e : Sym2 A) (z : V) : Prop :=
  x ≠ z ∧ y ≠ z ∧ s(c x z,c y z) = e

def palette (c : V → V → A) (x y : V) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ∃ z, Realizes c x y s(a,b) z
  symm := by
    constructor
    rintro a b ⟨ne,z,h⟩
    exact ⟨ne.symm,z,by rw [Sym2.eq_swap]; exact h⟩
  loopless := by
    constructor
    exact fun _ h => h.1 rfl

omit [Fintype V] [Fintype A] in
private theorem leg_pair (c : V → V → A) (x y z : V) (b : Bool) :
    s(leg c x y z b,leg c x y z (!b)) = s(c x z,c y z) := by
  cases b
  · exact Sym2.eq_swap
  · rfl

theorem from_matching (ne : x ≠ y) {P : (palette c x y).Subgraph}
    (hp : P.IsPerfectMatching) : RainbowAt c x y := by
  have pick : ∀ e : Sym2 A, ∃ z, e ∈ P.edgeSet → Realizes c x y e z := by
    intro e
    by_cases he : e ∈ P.edgeSet
    · induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨z,hz⟩ := (P.adj_sub (Subgraph.mem_edgeSet.mp he)).2
        exact ⟨z,fun _ => hz⟩
    · exact ⟨x,fun h => (he h).elim⟩
  choose g hg using pick
  let Z := univ.filter (fun z => x ≠ z ∧ y ≠ z ∧
    P.Adj (c x z) (c y z) ∧ g s(c x z,c y z) = z)
  have spec : ∀ z ∈ Z, x ≠ z ∧ y ≠ z ∧
      P.Adj (c x z) (c y z) ∧ g s(c x z,c y z) = z := fun _ h => (mem_filter.mp h).2
  have adj : ∀ z ∈ Z, ∀ b, P.Adj (leg c x y z b) (leg c x y z (!b)) := by
    intro z hz b
    rw [← Subgraph.mem_edgeSet,leg_pair]
    exact (spec z hz).2.2.1
  have inj : Function.Injective (fun p : Z × Bool => leg c x y p.1 p.2) := by
    rintro ⟨⟨z,hz⟩,b⟩ ⟨⟨w,hw⟩,a⟩ eq
    change leg c x y z b = leg c x y w a at eq
    have first := adj z hz b
    rw [eq] at first
    have other := hp.1.eq_of_adj_left first (adj w hw a)
    have zw : z = w := by
      have e : s(c x z,c y z) = s(c x w,c y w) := by
        rw [← leg_pair c x y z b,← leg_pair c x y w a,eq,other]
      exact (spec z hz).2.2.2.symm.trans ((congrArg g e).trans (spec w hw).2.2.2)
    subst w
    have ba : b = a := by
      have h := (P.adj_sub (spec z hz).2.2.1).ne
      cases b <;> cases a
      · rfl
      · exact (h eq.symm).elim
      · exact (h eq).elim
      · rfl
    subst a
    rfl
  have sur : Function.Surjective (fun p : Z × Bool => leg c x y p.1 p.2) := by
    intro i
    obtain ⟨j,a,_⟩ := Subgraph.isPerfectMatching_iff.mp hp i
    let z := g s(i,j)
    obtain ⟨l,r,e⟩ := hg s(i,j) (Subgraph.mem_edgeSet.mpr a)
    have hz : z ∈ Z := by
      refine mem_filter.mpr ⟨mem_univ _,l,r,?_,?_⟩
      · rw [← Subgraph.mem_edgeSet,e]
        exact a
      · rw [e]
    have hi : i ∈ s(c x z,c y z) := e.symm ▸ Sym2.mem_mk_left i j
    rcases Sym2.mem_iff.mp hi with h | h
    · exact ⟨(⟨z,hz⟩,true),h.symm⟩
    · exact ⟨(⟨z,hz⟩,false),h.symm⟩
  have bij := And.intro inj sur
  exact ⟨ne,Z,by simpa using Fintype.card_congr (Equiv.ofBijective _ bij),
    fun z hz => ⟨(spec z hz).1,(spec z hz).2.1⟩,bij⟩

#print axioms from_matching
end Bounds811
