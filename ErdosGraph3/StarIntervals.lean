import ErdosGraph3.StarOdd

/-!
# Erdős 552 at offset five and a consequence for Erdős 85

Let m be even, m >= 4096. If for some integer j >= 0,

    (4j)^2 + 10 <= m <= (4j+2)^2 - 16,

then R(C4, K(1,m^2+5)) <= m^2+m+6. This saves one from
Parsons' general bound. Compare Theorem 2 of Alcántara,
https://github.com/juanfran/erdos-552-cycle-star/blob/1875435/PROOF.md.
The two endpoint sequences below are outside the margins in that
theorem. Its threshold on m is lower. These results concern part
(i) and do not establish an unbounded deficit in part (ii).

Equivalently for the same parameters, minimum degree m+1 forces
a four-cycle on m^2+m+6 vertices. We include both formulations
with non-induced graph containment.
-/

noncomputable section
namespace Bounds552
open SimpleGraph
open scoped Classical
variable {m j : ℕ}

theorem no_five (ev : Even m) (large : 4096 ≤ m)
    (lo : (4*j)^2+10 ≤ m) (hi : m+16 ≤ (4*j+2)^2)
    (G : SimpleGraph (Fin (m^2+m+6))) (thin : Thin G)
    (b : ∀ x, m+1 ≤ G.degree x) : False := by
  have e : Fintype.card (Fin (m^2+m+6)) = (m+1)*m+1+5 := by
    rw [Fintype.card_fin]
    ring
  exact (regular thin e (by omega) b).impossible_five ev large lo hi

theorem erdos552_five (ev : Even m) (large : 4096 ≤ m)
    (lo : (4*j)^2+10 ≤ m) (hi : m+16 ≤ (4*j+2)^2) :
    ramsey (m^2+5) ≤ m^2+m+6 :=
  ramsey_upper (d := m+1) (by omega) (no_five ev large lo hi)

theorem erdos85_five (ev : Even m) (large : 4096 ≤ m)
    (lo : (4*j)^2+10 ≤ m) (hi : m+16 ≤ (4*j+2)^2) :
    force4 (m^2+m+6) ≤ m+1 :=
  force4_upper (no_five ev large lo hi)

theorem left_endpoint (hj : 16 ≤ j) :
    ramsey (((4*j)^2+10)^2+5) ≤ ((4*j)^2+10)^2 + ((4*j)^2+10) + 6 := by
  have e : Even ((4*j)^2+10) := by
    refine ⟨8*j^2+5,?_⟩
    ring
  exact erdos552_five (j := j) e (by nlinarith) le_rfl (by nlinarith)

theorem right_endpoint (hj : 16 ≤ j) :
    ramsey (((4*j+2)^2-16)^2+5) ≤ ((4*j+2)^2-16)^2 + ((4*j+2)^2-16) + 6 := by
  have e : Even ((4*j+2)^2-16) := by
    have u : Even ((4*j+2)^2) := ⟨8*j^2+8*j+2,by ring⟩
    obtain ⟨k,hk⟩ := u
    exact ⟨k-8,by omega⟩
  have h : (4*j)^2+10+16 ≤ (4*j+2)^2 := by nlinarith
  exact erdos552_five (j := j) e (by
    have : 4096 ≤ (4*j)^2 := by nlinarith
    omega)
    (by omega) (by omega)

theorem sample_ten : ramsey (4106^2+5) ≤ 4106^2+4106+6 :=
  left_endpoint (j := 16) (by decide)

theorem sample_sixteen : ramsey (4340^2+5) ≤ 4340^2+4340+6 :=
  right_endpoint (j := 16) (by decide)

#print axioms erdos552_five
#print axioms erdos85_five
#print axioms left_endpoint
#print axioms right_endpoint
end Bounds552
