import ErdosGraph3.CubeWindowCell

/-!
# Packing many windows with extra witnesses on both sides

The central zone has width w. Its pivot may be any direction
meeting the power condition. The extra witnesses are reserved
before choosing the pivot, so no additional loss of width is
needed in passing to the next window.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V}
  {w N m : ℕ} {f : Rules V}

def Available (I : Finset V) (f : Rules V) (N w : ℕ) :=
  ∀ K ⊆ I, K.card = w → ∃ i ∈ K, (N : ℝ)^3 * (power K f i - power I f i) ≤ 1

theorem Available.take (a : Available I f N w) (u : J ⊆ I)
    (z : 2*N^2 + w ≤ J.card) :
    ∃ (A : Cell I) (R : Finset V), A.span ⊆ J ∧ A.Cheap f N ∧ R ⊆ J ∧
      R.card + (2*N^2 + w) = J.card ∧ Apart A.span R := by
  obtain ⟨L,X,l,x,c,e,g⟩ := cut (J := J) (N^2) (by omega)
  obtain ⟨K,Y,k,y,d,t,b⟩ := cut (J := X) w (by omega)
  obtain ⟨H,R,h,r,s,v,q⟩ := cut (J := Y) (N^2) (by omega)
  have ku := (k.trans x).trans u
  obtain ⟨i,hi,p⟩ := a K ku d
  have hu := (h.trans y).trans x
  let B : Block I := ⟨i,L,H,ku hi,fun j hj => ⟨u (l hj),g j hj i (k hi)⟩,
    fun j hj => ⟨u (hu hj),b _ hi _ (h hj)⟩⟩
  let A : Cell I := ⟨B,K,ku,hi⟩
  refine ⟨A,R,?_,⟨c,s,p⟩,(r.trans y).trans x,by omega,?_⟩
  · change insert i (L ∪ H) ∪ K ⊆ J
    exact union_subset (insert_subset (x (k hi)) (union_subset l hu)) (k.trans x)
  · intro j hj m hm
    have a' : j ∈ insert i (L ∪ H) ∪ K := hj
    rcases mem_union.mp a' with a'|a'
    · rcases mem_insert.mp a' with rfl|a'
      · exact b _ hi m (r hm)
      rcases mem_union.mp a' with a'|a'
      · exact g j a' m (y (r hm))
      · exact q j a' m hm
    · exact b j a' m (r hm)

theorem Available.pack (a : Available I f N w) (u : J ⊆ I)
    (z : m * (2*N^2 + w) ≤ J.card) :
    ∃ T : Finset (Cell I), T.card = m ∧ (∀ A ∈ T, A.span ⊆ J) ∧
      (∀ A ∈ T, A.Cheap f N) ∧
      ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Apart A.span B.span ∨ Apart B.span A.span := by
  induction m generalizing J with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at z
    obtain ⟨A,R,s,c,r,t,b⟩ := a.take u (by omega)
    obtain ⟨T,l,h,e,g⟩ := ih (r.trans u) (by omega)
    have q (B : Cell I) (hb : B ∈ T) : Apart A.span B.span :=
      fun i hi j hj => b i hi j (h B hb hj)
    have o : A ∉ T := fun w => (q A w _ A.here _ A.here).false
    refine ⟨insert A T,by rw [card_insert_of_notMem o,l],?_,?_,?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl|v
      · exact s
      · exact (h _ v).trans r
    · intro B hB
      rcases mem_insert.mp hB with rfl|v
      · exact c
      · exact e _ v
    · intro B hB C hC ne
      rcases mem_insert.mp hB with rfl|d <;> rcases mem_insert.mp hC with rfl|f'
      · exact (ne rfl).elim
      · exact .inl (q _ f')
      · exact .inr (q _ d)
      · exact g B d C f' ne

end Window

#print axioms Window.Available.take
#print axioms Window.Available.pack
end Bounds86
