import ErdosGraph3.EarlyRamseySelection

/-!
# The terminal ordered selection forces a single-label clique

The number of labels enters only as a multiplicative cost.
Labels live on vertices of the stabilized graph, so an ordinary
two-colour off-diagonal bound can be used inside one fibre.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable [LinearOrder V]

def Red (c : Finset V → Bool) (E : SimpleGraph V) (Z : Finset V) :=
  E.IsClique (Z : Set V) ∧ MonoOn 3 c Z true

def length (q a n : ℕ) := q*(a+n).choose a

omit [Fintype V] in
lemma monoPair (w : Rado.Stable 2 c S T) (z₀ : z ∈ T) (e : A ⊆ S) {v : Bool}
    (g : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (insert z {x,y}) = v) :
    MonoOn 3 c A v := by
  have l : MonoOn 2 (fun D => c (insert z D)) A v := by
    intro D i j
    obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp j
    exact g x (i (by simp)) y (i (by simp)) h
  exact fun Q j => w.append e l z₀ Q (j.trans (subset_insert _ _))

omit [Fintype V] in
lemma find_red (w : Rado.Stable 2 c S T) (v : T.Nonempty)
    (f : Step.Avoid c 3 n false) (e : A ⊆ S) (b : (a+n).choose a ≤ #A) :
    ∃ Z ⊆ A, #Z = a ∧ MonoOn 3 c Z true := by
  obtain ⟨z,j⟩ := v
  let G : SimpleGraph V := {
    Adj x y := x ≠ y ∧ c (insert z {x,y}) = true
    symm := ⟨fun _ _ l => ⟨l.1.symm,by rw [pair_comm]; exact l.2⟩⟩
    loopless := ⟨fun _ l => l.1 rfl⟩ }
  by_contra l
  apply b.not_gt
  apply RamseyGaps.Avoid.binomial (G := G)
  constructor
  · intro B u g
    by_contra! x
    obtain ⟨Z,d,k⟩ := exists_subset_card_eq x.le
    exact l ⟨Z,d.trans u,k,monoPair w j ((d.trans u).trans e)
      (fun _ i _ h t => (g (d i) (d h) t).2)⟩
  intro B u g
  by_contra! x
  obtain ⟨Z,d,k⟩ := exists_subset_card_eq x.le
  exact f Z k (monoPair w j ((d.trans u).trans e) (fun _ i _ h t =>
    Bool.eq_false_iff.mpr fun a => (g (d i) (d h) t).2 ⟨t,a⟩))

omit [Fintype V] in
theorem finish (w : Rado.Stable 2 c S T) (v : T.Nonempty) (l : Labelled Γ S T)
    (f : Step.Avoid c 3 n false) (j : 0 < q) (g : #Γ ≤ q) (s : length q a n ≤ #S) :
    ∃ E ∈ Γ, ∃ Z ⊆ S, #Z = a ∧ Red c E Z := by
  unfold Labelled at l
  choose! F x y using l
  have b : 0 < (a+n).choose a := Nat.choose_pos (by omega)
  have k : ∃ E ∈ Γ, (a+n).choose a ≤ #(S.filter (fun z => F z = E)) := by
    by_contra! u
    have i := card_eq_sum_card_fiberwise (s := S) (t := Γ) (f := F) x
    have z : #S ≤ q*((a+n).choose a-1) := by
      rw [i]
      refine le_trans (b := ∑ _E ∈ Γ, ((a+n).choose a - 1)) ?_ ?_
      · exact sum_le_sum fun E e => Nat.le_sub_one_of_lt (u E e)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ g
    exact (Nat.mul_lt_mul_of_pos_left (show (a+n).choose a-1 < (a+n).choose a by omega)
      j).not_ge (s.trans z)
  obtain ⟨E,e,d⟩ := k
  obtain ⟨Z,m,r,h⟩ := find_red w v f (filter_subset _ S) d
  refine ⟨E,e,Z,m.trans (filter_subset _ _),r,?_,h⟩
  intro u i z t r
  obtain ⟨i₀,o⟩ := mem_filter.mp (m i)
  obtain ⟨t₀,p⟩ := mem_filter.mp (m t)
  rcases lt_or_gt_of_ne r with a|a
  · rw [←o]
    exact y u i₀ z (mem_union_left _ t₀) a
  rw [←p]
  exact (y z t₀ u (mem_union_left _ i₀) a).symm

#print axioms find_red
#print axioms finish
end Bounds562.Early
