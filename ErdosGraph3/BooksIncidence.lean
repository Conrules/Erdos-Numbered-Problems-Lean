import ErdosGraph3.BooksThreshold

/-!
# Triangle incidence and deletion

Each triangle accounts for exactly three edges. In a graph of book
size below r, deleting d edges can hit at most (r-1)d triangles.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset
variable {V : Type*} [Fintype V] {G H : SimpleGraph V} {r : ℕ}

def sides (G : SimpleGraph V) (t : Finset V) : Finset (Sym2 V) := by
  classical
  exact (edges G).filter fun e => e ∈ t.sym2

@[simp] theorem side_mem {t : Finset V} {e : Sym2 V} :
    e ∈ sides G t ↔ e ∈ edges G ∧ e ∈ t.sym2 := by
  classical
  simp [sides]

theorem sides_eq [DecidableEq V] {a b c : V} (ab : G.Adj a b)
    (ac : G.Adj a c) (bc : G.Adj b c) :
    sides G {a,b,c} = {s(a,b),s(a,c),s(b,c)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [side_mem,edge_mem,mem_edgeSet]
    simp only [mem_sym2_iff,Sym2.mem_iff,forall_eq_or_imp,forall_eq,
      mem_insert,mem_singleton,Sym2.eq_iff]
    constructor
    · rintro ⟨adj,(rfl|rfl|rfl),(rfl|rfl|rfl)⟩ <;> simp_all
    · rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      all_goals simp [ab,ac,bc,ab.symm,ac.symm,bc.symm]

theorem sides_card {t : Finset V} (ht : t ∈ triangles G) : #(sides G t) = 3 := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (triangle_mem.mp ht)
  rw [sides_eq ab ac bc]
  exact card_eq_three.mpr ⟨_,_,_,by simp [ac.ne,bc.ne],by simp [ab.ne,ac.ne,bc.ne],
    by simp [ac.ne,ab.ne],rfl⟩

theorem Valid.triangle_lower (v : Valid G r) : #(edges G) ≤ #(triangles G)*3 := by
  classical
  rw [← mul_one #(edges G)]
  refine card_mul_le_card_mul (fun e t => e ∈ t.sym2) ?_ ?_
  · intro e he
    exact (v e he).1
  · intro t ht
    exact (sides_card ht).le

theorem Valid.triangle_upper (v : Valid G r) :
    #(triangles G)*3 ≤ #(edges G)*(r-1) := by
  classical
  refine card_mul_le_card_mul (fun t e => e ∈ t.sym2) ?_ ?_
  · intro t ht
    exact (sides_card ht).ge
  · intro e he
    change #(pages G e) ≤ r-1
    have := (v e he).2
    omega

theorem edges_mono (sub : H ≤ G) : edges H ⊆ edges G := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [edge_mem,mem_edgeSet] at *
    exact sub he

open scoped Classical in
theorem Valid.hit (v : Valid G r) (free : H.CliqueFree 3) :
    #(triangles G) ≤ #(edges G \ edges H)*(r-1) := by
  classical
  rw [← mul_one #(triangles G)]
  refine card_mul_le_card_mul (fun t e => e ∈ t.sym2) ?_ ?_
  · intro t ht
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp (triangle_mem.mp ht)
    apply card_pos.mpr
    by_contra missing
    have none : ∀ e ∈ edges G \ edges H, e ∉ ({a,b,c} : Finset V).sym2 := by
      intro e he hb
      exact missing ⟨e,mem_filter.mpr ⟨he,hb⟩⟩
    have all : sides G {a,b,c} ⊆ edges H := by
      intro e he
      obtain ⟨eg,et⟩ := side_mem.mp he
      by_contra no
      exact none e (mem_sdiff.mpr ⟨eg,no⟩) et
    rw [sides_eq ab ac bc] at all
    have pairs : H.Adj a b ∧ H.Adj a c ∧ H.Adj b c := by
      simpa [Finset.subset_iff] using all
    exact free _ (is3Clique_triple_iff.mpr pairs)
  · intro e he
    change #(pages G e) ≤ r-1
    have := (v e (mem_sdiff.mp he).1).2
    omega

theorem Valid.delete_bound (v : Valid G r) (sub : H ≤ G) (free : H.CliqueFree 3) :
    #(edges G) ≤ (#(edges G) - #(edges H))*(r-1)*3 := by
  classical
  have d := v.hit free
  rw [card_sdiff_of_subset (edges_mono sub)] at d
  exact v.triangle_lower.trans (Nat.mul_le_mul_right 3 d)

end Bounds600
