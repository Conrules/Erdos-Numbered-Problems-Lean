import ErdosGraph3.StarMoment

/-!
# Adjacent defect neighbourhoods with dominating vertices

A direct four-cycle argument for the comparison underlying
Alcántara's cubic defect estimate (section 4 of
https://github.com/juanfran/erdos-552-cycle-star/blob/1875435/PROOF.md).
It applies to every defect r at least three. If each of two
disjoint neighbourhoods has a dominating vertex, no graph of
cross edges without isolates can avoid a four-cycle.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {x y : V}

def Hub (G : SimpleGraph V) (x : V) :=
  ∃ a, (gap G).Adj x a ∧ ∀ u, (gap G).Adj x u → u ≠ a → G.Adj a u

def hubs (G : SimpleGraph V) := univ.filter (Hub G)

theorem Near.hubs_meet (h : Near G m r) (hr : 3 ≤ r)
    (hx : Hub G x) (hy : Hub G y) (xy : G.Adj x y) :
    ∃ z, (gap G).Adj x z ∧ (gap G).Adj y z := by
  obtain ⟨a,xa,s⟩ := hx
  obtain ⟨b,yb,t⟩ := hy
  by_contra! dis
  have ab : a ≠ b := fun e => dis a xa (e.symm ▸ yb)
  by_cases edge : G.Adj a b
  · have all (u : V) (xu : (gap G).Adj x u) (ua : u ≠ a) : G.Adj b u := by
      obtain ⟨v,yv,uv⟩ := h.switch xy.symm xu
      by_cases vb : v = b
      · exact vb ▸ uv.symm
      have av : a ≠ v := fun e => dis a xa (e.symm ▸ yv)
      have ub := h.thin av (s u xu ua) uv.symm edge (t v yv vb).symm
      exact (dis u xu (ub.symm ▸ yb)).elim
    have z : 1 < #(((gap G).neighborFinset x).erase a) := by
      rw [card_erase_of_mem (((gap G).mem_neighborFinset _ _).mpr xa),
        card_neighborFinset_eq_degree,h.missing]
      omega
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp z
    simp only [mem_erase,mem_neighborFinset] at hu hv
    exact uv (h.thin ab (s u hu.2 hu.1) (all u hu.2 hu.1) (s v hv.2 hv.1) (all v hv.2 hv.1))
  · obtain ⟨v,yv,av⟩ := h.switch xy.symm xa
    obtain ⟨u,xu,bu⟩ := h.switch xy yb
    have ua : u ≠ a := fun e => edge (e ▸ bu.symm)
    have vb : v ≠ b := fun e => edge (e ▸ av)
    have eq := h.thin ab (s u xu ua) bu av (t v yv vb)
    exact dis u xu (eq.symm ▸ yv)

theorem Near.hubs_bound (h : Near G m r) (hr : 3 ≤ r)
    (hx : x ∈ hubs G) : hit G (hubs G) x ≤ (r : ℝ)*((r : ℝ)-1) := by
  let D := gap G
  let W (z : V) := (D.neighborFinset z).erase x
  have sub : hubs G ∩ G.neighborFinset x ⊆ (D.neighborFinset x).biUnion W := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    rw [mem_neighborFinset] at b
    obtain ⟨z,xz,yz⟩ := h.hubs_meet hr (mem_filter.mp hx).2 (mem_filter.mp a).2 b
    exact mem_biUnion.mpr ⟨z,(D.mem_neighborFinset _ _).mpr xz,
      mem_erase.mpr ⟨b.ne.symm,(D.mem_neighborFinset _ _).mpr yz.symm⟩⟩
  have cnt (z : V) (hz : z ∈ D.neighborFinset x) : #(W z) = r-1 := by
    have e := (D.mem_neighborFinset _ _).mp hz
    unfold W
    rw [card_erase_of_mem ((D.mem_neighborFinset _ _).mpr e.symm),
      card_neighborFinset_eq_degree,h.missing]
  have a := (card_le_card sub).trans card_biUnion_le
  rw [sum_congr rfl cnt,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,h.missing] at a
  rw [hit_card,← Nat.cast_one (R := ℝ),← Nat.cast_sub (show 1 ≤ r by omega)]
  exact_mod_cast a

#print axioms Near.hubs_bound
end Bounds552
