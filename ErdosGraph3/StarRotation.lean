import ErdosGraph3.StarDirection
import ErdosGraph3.StarGap

/-!
# A permutation whose forward and backward steps describe a two-factor

There is one chosen outgoing dart and one chosen incoming dart
at each vertex. Moving along the former defines the permutation.
-/

noncomputable section
namespace Bounds552.Two
open SimpleGraph Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]

theorem other (reg : ∀ x, H.degree x = 2) (d : H.Dart) :
    ∃! e : H.Dart, e.fst = d.fst ∧ e ≠ d := by
  have u : #((H.neighborFinset d.fst).erase d.snd) = 1 := by
    rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr d.adj),
      card_neighborFinset_eq_degree,reg]
  obtain ⟨z,hz⟩ := card_eq_one.mp u
  have s : z ≠ d.snd ∧ H.Adj d.fst z := by
    have a : z ∈ (H.neighborFinset d.fst).erase d.snd := hz ▸ mem_singleton_self z
    simpa only [mem_erase,mem_neighborFinset] using a
  refine ⟨⟨(d.fst,z),s.2⟩,⟨rfl,fun e => s.1 (congrArg (fun t : H.Dart => t.snd) e)⟩,?_⟩
  rintro e ⟨a,b⟩
  apply Dart.ext
  refine Prod.ext a ?_
  have c : e.snd ∈ (H.neighborFinset d.fst).erase d.snd :=
    mem_erase.mpr ⟨fun k => b (Dart.ext _ _ (Prod.ext a k)),
      (H.mem_neighborFinset _ _).mpr (a ▸ e.adj)⟩
  rw [hz,mem_singleton] at c
  exact c

theorem outgoing (reg : ∀ x, H.degree x = 2) :
    ∃ u : H.Dart → Prop, (∀ d, u d.symm ↔ ¬ u d) ∧
      (∀ x, ∃! d : H.Dart, d.fst = x ∧ u d) ∧
      (∀ x, ∃! d : H.Dart, d.fst = x ∧ ¬ u d) := by
  let f (d : H.Dart) := (other reg d).choose
  have spec (d : H.Dart) : (f d).fst = d.fst ∧ f d ≠ d := (other reg d).choose_spec.1
  have eq (d e : H.Dart) (h : e.fst = d.fst) (ne : e ≠ d) : e = f d :=
    (other reg d).choose_spec.2 e ⟨h,ne⟩
  have sf : Function.Involutive f := fun d =>
    (eq (f d) d (spec d).1.symm (spec d).2.symm).symm
  obtain ⟨u,uf,ur⟩ := directions sf Dart.symm_involutive (fun d => (spec d).2) Dart.symm_ne
  have make (v : H.Dart → Prop) (flip : ∀ d, v (f d) ↔ ¬ v d) (x : V) :
      ∃! d : H.Dart, d.fst = x ∧ v d := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(H.neighborFinset x) by
      rw [card_neighborFinset_eq_degree,reg]; decide)
    let d : H.Dart := ⟨(x,y),(H.mem_neighborFinset _ _).mp hy⟩
    have ex : ∃ e : H.Dart, e.fst = x ∧ v e := by
      by_cases b : v d
      · exact ⟨d,rfl,b⟩
      exact ⟨f d,(spec d).1,(flip d).mpr b⟩
    obtain ⟨e,h,z⟩ := ex
    refine ⟨e,⟨h,z⟩,?_⟩
    rintro a ⟨p,q⟩
    by_contra ne
    rw [eq e a (p.trans h.symm) ne] at q
    exact (flip _).mp q z
  exact ⟨u,ur,make u uf,make (fun d => ¬ u d) (fun d => not_congr (uf d))⟩

def Rotation (H : SimpleGraph V) (p : Perm V) : Prop :=
  (∀ x y, H.Adj x y ↔ y = p x ∨ y = p.symm x) ∧ ∀ x, p x ≠ p.symm x

theorem rotate (reg : ∀ x, H.degree x = 2) : ∃ p, Rotation H p := by
  obtain ⟨u,rev,ou,inc⟩ := outgoing reg
  let a (x) := (ou x).choose
  let b (x) := (inc x).choose
  have sa (x) : (a x).fst = x ∧ u (a x) := (ou x).choose_spec.1
  have sb (x) : (b x).fst = x ∧ ¬ u (b x) := (inc x).choose_spec.1
  have left (x) : (a x).symm = b (a x).snd :=
    (inc _).choose_spec.2 _ ⟨rfl,fun z => (rev _).mp z (sa x).2⟩
  have right (x) : (b x).symm = a (b x).snd :=
    (ou _).choose_spec.2 _ ⟨rfl,(rev _).mpr (sb x).2⟩
  let p : Perm V := ⟨fun x => (a x).snd,fun x => (b x).snd,
    fun x => by dsimp only; rw [← left]; exact (sa x).1,fun x => by dsimp only; rw [← right]; exact (sb x).1⟩
  refine ⟨p,?_,?_⟩
  · intro x y
    constructor
    · intro xy
      let d : H.Dart := ⟨(x,y),xy⟩
      by_cases v : u d
      · exact Or.inl (congrArg (fun e : H.Dart => e.snd)
          ((ou x).choose_spec.2 d ⟨rfl,v⟩))
      exact Or.inr (congrArg (fun e : H.Dart => e.snd)
        ((inc x).choose_spec.2 d ⟨rfl,v⟩))
    · rintro (rfl|rfl)
      · have h := (a x).adj
        rw [(sa x).1] at h
        exact h
      · have h := (b x).adj
        rw [(sb x).1] at h
        exact h
  · intro x e
    have t : a x = b x := Dart.ext _ _ (Prod.ext ((sa x).1.trans (sb x).1.symm) e)
    exact (sb x).2 (t ▸ (sa x).2)

#print axioms rotate
end Bounds552.Two
