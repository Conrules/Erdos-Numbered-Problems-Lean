import ErdosGraph3.TwelveStages
import ErdosGraph3.TwelveCross

/-!
# Two counts of labelled rainbow copies

An abundant vertex can be placed in row zero in at least k⁶ ways.
For two vertices strongly represented on their respective rows,
a wrong edge between their types gives at least k⁵ completions.
The second count fixes a row and column, including their order.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d m t q k : ℕ}


def Abundant (X : Mass) (q : ℕ) : Prop :=
  ∃ g u v : J → I, Full g u v ∧ ∀ j, q ≤ X (v j) (g j)

def pivots (c : V → V → I) (U : I → Finset V) (q : ℕ) : Finset V :=
  {x | Abundant (profile c U x) q}

def initial (z : Lab V) := z.1 0

theorem Spread.three_cols (h : Spread c U m t) (hc : Balanced c d)
    (hs : Steps m t q k)
    (hu : ∀ i, stage m t (stage m t (stage m t k)) ≤ #(U i))
    {x : V} (hx : Abundant (profile c U x) q) :
    k^6 ≤ #(fibre (copies c univ) initial x) := by
  obtain ⟨g,u,v,hf,hg⟩ := hx
  let W := fun i => U (u i)
  let X := pool c U x (v 0) (g 0)
  have hx' : X ⊆ U (v 0) := filter_subset _ _
  have hw (i) : W i ⊆ U (u i) := Subset.rfl
  have hh := h.choose hs.pos (hs.more (hs.more hs.pay)) hx' hw (fun i => hu (u i))
    (hs.wide.trans (hg 0))
  rw [show 6 = 5+1 by rfl,pow_succ']
  refine (Nat.mul_le_mul_right _ hh).trans (by_fibres _ _ (fun z => z.2 0) ?_)
  intro y hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hz : ∀ i, stage m t (stage m t k) ≤ #(startRows c U u (v 0) y i) := by
    intro i
    have he : keepRows c u W (v 0) y i ⊆ startRows c U u (v 0) y i := by
      intro z hz
      obtain ⟨ha,hb⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨ha,hb⟩
    exact (hy' i).trans (card_le_card he)
  refine (h.two_cols hc hs hf ((mem_filter.mp hy).2) (fun j _ => hg j) hz).trans ?_
  apply card_le_card
  intro z hmem
  obtain ⟨hmem,he⟩ := in_fibre.mp hmem
  exact in_fibre.mpr ⟨in_fibre.mpr ⟨hmem,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩

theorem Spread.pivot_count (h : Spread c U m t) (hc : Balanced c d)
    (hs : Steps m t q k)
    (hu : ∀ i, stage m t (stage m t (stage m t k)) ≤ #(U i)) :
    #(pivots c U q)*k^6 ≤ labelled c :=
  by_fibres _ _ initial fun _ hx => h.three_cols hc hs hu (mem_filter.mp hx).2

def Tracks (X : Mass) (a : I) (q : ℕ) := ∀ j, q ≤ X j (L a j)

theorem Spread.error_count (h : Spread c U m t) (hc : Balanced c d)
    (hs : Steps m t q k) {A : Finset V} {τ : V → I}
    (ha : ∀ x ∈ A, Tracks (profile c U x) (τ x) q) :
    #(arcs A A (crossWrong c τ))*k^5 ≤ labelled c := by
  refine by_fibres _ _ endpoints ?_
  rintro ⟨x,y⟩ hp
  obtain ⟨hx,hy,hne,he⟩ := in_arcs.mp hp
  obtain ⟨S,hS,hf⟩ := corner_count hne he
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #S by omega)
  have hn : edge c (first (τ x) (c x y) w 0) x y := ⟨fun e => hne (congrArg τ e),rfl⟩
  refine h.two_cols hc hs (hf w hw) hn ?_ ?_
  · intro j hj
    induction j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => simpa only [first,join_succ] using ha x hx (w.2 j)
  intro i
  exact hs.two.trans (ha y hy (w.1 i))

#print axioms Spread.pivot_count
#print axioms Spread.error_count
end Bounds811.Twelve
