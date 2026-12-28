import ErdosGraph3.SizeBase

/-!
# Greedy extension of a blue copy

The first lemma charges the precise sum of forbidden degrees. The general
peeling criterion also works when we begin with a prescribed copy on L.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A L : Finset W} {B S : Finset V} {D d : ℕ}

theorem Fits.mono (h : Fits H G A B) (b : B ⊆ S) : Fits H G A S := by
  obtain ⟨f,i,m,g⟩ := h
  exact ⟨f,i,fun x hx => b (m x hx),g⟩

theorem Fits.insert {x : W} (h : Fits H G A B) (hx : x ∉ A)
    (room : ∀ f : W → V, (∀ y ∈ A, f y ∈ B) →
      #A + ∑ y ∈ near H A x, deg G B (f y) < #B) :
    Fits H G (insert x A) B := by
  obtain ⟨f,i,m,g⟩ := h
  let bad := A.image f ∪ (near H A x).biUnion (fun y => near G B (f y))
  have bd : #bad < #B :=
    lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_biUnion_le)) (room f m)
  obtain ⟨v,hv,z⟩ := exists_mem_notMem_of_card_lt_card bd
  have fresh (y : W) (hy : y ∈ A) : f y ≠ v :=
    fun e => z (mem_union.mpr (.inl (mem_image.mpr ⟨y,hy,e⟩)))
  have ok (y : W) (hy : y ∈ A) (a : H.Adj x y) : ¬ G.Adj (f y) v :=
    fun e => z (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨y,mem_near.mpr ⟨hy,a⟩,mem_near.mpr ⟨hv,e⟩⟩)))
  let p := Function.update f x v
  have px : p x = v := Function.update_self ..
  have py (y : W) (hy : y ∈ A) : p y = f y :=
    Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) ..
  refine ⟨p,?_,?_,?_⟩
  · intro y hy w hw e
    rcases mem_insert.mp hy with rfl | sy <;> rcases mem_insert.mp hw with rfl | sw
    · rfl
    · rw [px,py _ sw] at e
      exact (fresh _ sw e.symm).elim
    · rw [py _ sy,px] at e
      exact (fresh _ sy e).elim
    · rw [py _ sy,py _ sw] at e
      exact i sy sw e
  · intro y hy
    rcases mem_insert.mp hy with rfl | sy
    · rwa [px]
    · rw [py _ sy]
      exact m _ sy
  · intro y hy w hw a
    rcases mem_insert.mp hy with rfl | sy <;> rcases mem_insert.mp hw with rfl | sw
    · exact (a.ne rfl).elim
    · rw [px,py _ sw]
      exact fun e => ok _ sw a e.symm
    · rw [py _ sy,px]
      exact ok _ sy a.symm
    · rw [py _ sy,py _ sw]
      exact g _ sy _ sw a

theorem Fits.extend (base : Fits H G L B) (sub : L ⊆ A)
    (red : ∀ v ∈ B, deg G B v ≤ D)
    (step : ∀ T ⊆ A, L ⊆ T → T ≠ L →
      ∃ x ∈ T, x ∉ L ∧ #T + deg H T x * D ≤ #B) : Fits H G A B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases eq : A = L
    · rwa [eq]
    obtain ⟨x,hx,out,room⟩ := step A Subset.rfl sub eq
    have sub' : L ⊆ A.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => out (e ▸ hy),sub hy⟩
    have h := ih _ (erase_ssubset hx) sub'
      (fun T st => step T (st.trans (erase_subset _ _)))
    suffices Fits H G (Insert.insert x (A.erase x)) B by rwa [insert_erase hx] at this
    apply h.insert (notMem_erase _ _)
    intro f hf
    have cost : ∑ y ∈ near H (A.erase x) x, deg G B (f y) ≤ deg H A x * D := by
      calc
        _ ≤ ∑ _y ∈ near H (A.erase x) x, D :=
          sum_le_sum (fun y hy => red _ (hf y (mem_near.mp hy).1))
        _ = deg H (A.erase x) x * D := by simp [deg]
        _ ≤ _ := Nat.mul_le_mul_right D (deg_mono H (erase_subset _ _) x)
    have sz := card_lt_card (erase_ssubset hx)
    omega

theorem greedy [Nonempty V] (small : Degenerate H A d)
    (red : ∀ v ∈ B, deg G B v ≤ D) (room : #A + d * D ≤ #B) :
    Fits H G A B := by
  have emp : Fits H G ∅ B := ⟨fun _ => Classical.arbitrary V, by simp⟩
  apply emp.extend (empty_subset _) red
  intro T st _ ne
  obtain ⟨x,hx,lo⟩ := small T st (nonempty_iff_ne_empty.mpr ne)
  exact ⟨x,hx,notMem_empty _,(Nat.add_le_add (card_le_card st)
    (Nat.mul_le_mul_right D lo)).trans room⟩

#print axioms Fits.extend
#print axioms greedy
end Bounds567
