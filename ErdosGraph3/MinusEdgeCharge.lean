import ErdosGraph3.MinusEdgeLocal

/-!
# Accounting for overlapping extensions of a square

For an ordered diagonal keep the first endpoint and
replace the second by the unique third common neighbor.
When the opposite diagonal is also heavy, this map
charges an actual edge whose codegree is at most three.
The polynomial inequality uses (d-4)² ≥ 0.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

variable [Fintype V] {p q : V × V} {S : Finset V}

def light (G : SimpleGraph V) (q : V × V) := code G q ≤ 2

def short (G : SimpleGraph V) (q : V × V) := G.Adj q.1 q.2 ∧ code G q ≤ 3

def charge (G : SimpleGraph V) (q : V × V) : ℕ :=
  (if light G q then 1 else 0) + (if short G q then 1 else 0)

/-- For a diagonal of codegree at least three, each opposite diagonal
of codegree at least three injects into an ordered edge of bounded
codegree between common neighbors. -/
lemma exceptional (h : Avoid G) (ab : p.1 ≠ p.2) (high : 3 ≤ code G p) :
    #((across G p).filter (fun q => ¬ light G q)) ≤
      #((across G p).filter (short G)) := by
  choose z hz xz yz using spare high
  let f : V × V → V × V := fun q => (q.1,z q.1 q.2)
  have in_across (q : V × V) (u : q ∈ across G p) : f q ∈ across G p :=
    mem_offDiag.mpr ⟨(mem_offDiag.mp u).1,hz _ _,xz _ _⟩
  apply card_le_card_of_injOn f
  · intro q hq
    obtain ⟨t,m⟩ := mem_filter.mp hq
    have g := forced h ab t (lt_of_not_ge m) (hz _ _) (xz _ _) (yz _ _)
    exact mem_filter.mpr ⟨in_across q t,g.1,opposite_le h ab (in_across q t) high⟩
  intro q hq r hr e
  obtain ⟨t,m⟩ := mem_filter.mp hq
  have g := (forced h ab t (lt_of_not_ge m) (hz _ _) (xz _ _) (yz _ _)).2
  obtain ⟨_,i,j⟩ := mem_offDiag.mp (mem_filter.mp hr).1
  have b : q.1 = r.1 := (congrArg Prod.fst e : (f q).1 = (f r).1)
  have c : z q.1 q.2 = z r.1 r.2 := congrArg Prod.snd e
  have s := g i
  rw [mem_insert,mem_insert,mem_singleton] at s
  apply Prod.ext b
  rcases s with u|u|u
  · exact (j (b.symm.trans u.symm)).elim
  · exact u.symm
  exact (yz r.1 r.2 (u.trans c)).elim

lemma enough (h : Avoid G) (ab : p.1 ≠ p.2) (high : 3 ≤ code G p) :
    #(across G p) ≤ ∑ q ∈ across G p, charge G q := by
  rw [← card_filter_add_card_filter_not (s := across G p) (light G)]
  simp only [charge,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_left (exceptional h ab high) _

lemma size_across (G : SimpleGraph V) (p : V × V) :
    #(across G p) = code G p * code G p - code G p := offDiag_card _

def direct (G : SimpleGraph V) (p : V × V) : ℕ := if G.Adj p.1 p.2 then 1 else 0

lemma short_pay (G : SimpleGraph V) (p : V × V) :
    #(across G p) * (if short G p then 1 else 0) ≤ 6*direct G p := by
  by_cases t : short G p
  · rw [if_pos t,mul_one,size_across,direct,if_pos t.1]
    have := t.2
    have z := Nat.mul_le_mul_left (code G p) this
    omega
  rw [if_neg t,mul_zero]
  exact Nat.zero_le _

theorem balance (h : Avoid G) (ab : p.1 ≠ p.2) :
    7*code G p + #(across G p)*charge G p ≤
      16 + 6*direct G p + ∑ q ∈ across G p, charge G q := by
  have a := short_pay G p
  rw [charge,mul_add]
  by_cases u : light G p
  · rw [if_pos u,mul_one]
    have k : code G p ≤ 2 := u
    have t := Nat.mul_le_mul_left (code G p) k
    have r := size_across G p
    omega
  rw [if_neg u,mul_zero]
  have w := enough h ab (lt_of_not_ge u)
  have v : 7*code G p ≤ 16 + #(across G p) := by
    rw [size_across]
    have r : 7*code G p + code G p ≤ 16+code G p*code G p := by
      nlinarith [sq_nonneg ((code G p:ℤ)-4)]
    omega
  omega

#print axioms exceptional
#print axioms enough
#print axioms balance
end Bounds766.Missing
