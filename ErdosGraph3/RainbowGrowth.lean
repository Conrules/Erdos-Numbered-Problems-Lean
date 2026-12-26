import ErdosGraph3.RainbowPoles
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Growing a rainbow core by forest attachments

In each step a new vertex has at most one neighbour among the earlier
vertices. The parent parameter can be arbitrary when there is no earlier
neighbour. In particular the construction allows new components.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph
open scoped Classical
variable {A V X : Type*} [Fintype A] [Fintype V] [Fintype X]
  {G : SimpleGraph X} {d : ℕ} {c : V → V → A} {S B : Finset X}
  {f : X → V} {v p : X}

inductive Grows (G : SimpleGraph X) (B : Finset X) : Finset X → Prop
  | start : Grows G B B
  | step {S : Finset X} (old : Grows G B S) (v p : X) (fresh : v ∉ S)
      (parent : ∀ i ∈ S, G.Adj v i → i = p) : Grows G B (insert v S)

structure Placed (G : SimpleGraph X) (c : V → V → A) (S : Finset X) (f : X → V) : Prop where
  inj : Set.InjOn f S
  rainbow : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → ∀ k ∈ S, ∀ l ∈ S, G.Adj k l →
    c (f i) (f j) = c (f k) (f l) → s(i,j) = s(k,l)

theorem free_colour [Nonempty A] (h : Balanced c d) (size : G.edgeSet.ncard ≤ Fintype.card A)
    (fresh : v ∉ S) (p : X) (f : X → V) :
    ∃ a, G.Adj v p → ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → c (f i) (f j) ≠ a := by
  by_cases b : G.Adj v p
  · let e : G.edgeSet := ⟨s(v,p),b⟩
    let lab : G.edgeSet → A := fun t =>
      Sym2.lift ⟨fun i j => c (f i) (f j),fun _ _ => h.symm _ _⟩ t.val
    let used := (univ.erase e).image lab
    have a : #used < Fintype.card A := by
      have cap : Fintype.card G.edgeSet ≤ Fintype.card A := by
        simpa only [Fintype.card_eq_nat_card,Nat.card_coe_set_eq] using size
      exact lt_of_le_of_lt card_image_le
        ((card_erase_lt_of_mem (mem_univ e)).trans_le (by simpa using cap))
    obtain ⟨k,_,absent⟩ := exists_mem_notMem_of_card_lt_card
      (show #used < #(univ : Finset A) by simpa using a)
    refine ⟨k,fun _ i hi j hj adj eq => absent ?_⟩
    let z : G.edgeSet := ⟨s(i,j),adj⟩
    have ze : z ≠ e := by
      intro q
      have w : s(i,j) = s(v,p) := congrArg Subtype.val q
      rcases Sym2.eq_iff.mp w with t | t
      · exact fresh (t.1 ▸ hi)
      · exact fresh (t.2 ▸ hj)
    exact mem_image.mpr ⟨z,mem_erase.mpr ⟨ze,mem_univ _⟩,eq⟩
  · obtain ⟨k⟩ := ‹Nonempty A›
    exact ⟨k,fun a => (b a).elim⟩

omit [Fintype A] in
theorem fresh_vertex (h : Balanced c d) (large : Fintype.card X ≤ d)
    (fresh : v ∉ S) (p : X) (f : X → V) (a : A) :
    ∃ w : V, w ∉ S.image f ∧ c w (f p) = a := by
  have lt : #(S.image f) < d := by
    have e : #S < #(univ : Finset X) := card_lt_card
      (ssubset_iff_of_subset (subset_univ _) |>.mpr ⟨v,mem_univ _,fresh⟩)
    rw [card_univ] at e
    exact (card_image_le.trans_lt e).trans_le large
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_eq (h.degree (f p) a).symm)
  exact ⟨w,nw,(h.symm w _).trans (mem_filter.mp hw).2.2⟩

theorem Placed.step [Nonempty A] (placed : Placed G c S f) (h : Balanced c d)
    (size : G.edgeSet.ncard ≤ Fintype.card A) (large : Fintype.card X ≤ d)
    (fresh : v ∉ S) (p : X) (parent : ∀ i ∈ S, G.Adj v i → i = p) :
    ∃ g, Placed G c (insert v S) g := by
  obtain ⟨a,free⟩ := free_colour h size fresh p f
  obtain ⟨w,nw,col⟩ := fresh_vertex h large fresh p f a
  let g := fun i => if i = v then w else f i
  have old : ∀ i ∈ S, g i = f i := by
    intro i hi
    exact if_neg (fun (e : i = v) => fresh (e ▸ hi))
  have new : g v = w := if_pos rfl
  have diff : ∀ i ∈ S, w ≠ f i :=
    fun i hi e => nw (mem_image.mpr ⟨i,hi,e.symm⟩)
  have classify : ∀ i ∈ insert v S, ∀ j ∈ insert v S, G.Adj i j →
      (i ∈ S ∧ j ∈ S ∧ c (g i) (g j) = c (f i) (f j)) ∨
      (s(i,j) = s(v,p) ∧ G.Adj v p ∧ c (g i) (g j) = a) := by
    intro i hi j hj adj
    rcases mem_insert.mp hi with rfl | u
    · have e := (mem_insert.mp hj).resolve_left adj.ne.symm
      obtain rfl := parent _ e adj
      exact Or.inr ⟨rfl,adj,by rw [new,old _ e,col]⟩
    rcases mem_insert.mp hj with rfl | t
    · obtain rfl := parent _ u adj.symm
      exact Or.inr ⟨Sym2.eq_swap,adj.symm,by rw [h.symm,new,old _ u,col]⟩
    · exact Or.inl ⟨u,t,by rw [old _ u,old _ t]⟩
  refine ⟨g,⟨?_,?_⟩⟩
  · intro i hi j hj eq
    rcases mem_insert.mp hi with rfl | u <;> rcases mem_insert.mp hj with rfl | t
    · rfl
    · rw [new,old _ t] at eq
      exact (diff _ t eq).elim
    · rw [old _ u,new] at eq
      exact (diff _ u eq.symm).elim
    · rw [old _ u,old _ t] at eq
      exact placed.inj u t eq
  · intro i hi j hj ij k hk l hl kl eq
    rcases classify i hi j hj ij with ⟨u,t,e⟩ | ⟨q,r,e⟩ <;>
      rcases classify k hk l hl kl with ⟨b,z,m⟩ | ⟨s',a',m⟩
    · exact placed.rainbow i u j t ij k b l z kl (e.symm.trans (eq.trans m))
    · exact (free a' i u j t ij (e.symm.trans (eq.trans m))).elim
    · exact (free r k b l z kl (m.symm.trans (eq.symm.trans e))).elim
    · exact q.trans s'.symm

theorem Grows.embed [Nonempty A] (build : Grows G B S)
    (start : ∃ f, Placed G c B f) (h : Balanced c d)
    (size : G.edgeSet.ncard ≤ Fintype.card A) (large : Fintype.card X ≤ d) :
    ∃ f, Placed G c S f := by
  induction build with
  | start => exact start
  | step _ _ p fresh parent ih =>
    obtain ⟨f,hf⟩ := ih
    exact hf.step h size large fresh p parent

#print axioms Grows.embed
end Bounds811
