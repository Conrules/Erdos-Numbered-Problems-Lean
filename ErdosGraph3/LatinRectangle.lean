import ErdosGraph3.LatinOrder

/-!
# From the alternating positions to an actual two-by-four rectangle

The columns are chosen by the inverse of the first row. The
renumbering of the colours sends their entries to 0,2,4,6 in
that row and to 1,3,5,7 in the other.
-/

namespace Bounds811.Latin
abbrev J := Fin 4

def Square (L : I → I → I) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective (fun i => L i j))

def paint {A : Type*} (L : I → I → A) (i j : I) (f : J → I) (x : J × Bool) : A :=
  if x.2 then L i (f x.1) else L j (f x.1)

def Rectangle {A : Type*} (L : I → I → A) (i j : I) (f : J → I) :=
  Function.Injective (paint L i j f)

theorem Rectangle.columns {A : Type*} {L : I → I → A} {i j : I} {f : J → I}
    (h : Rectangle L i j f) : Function.Injective f := by
  intro x y e
  have a : (x,true) = (y,true) := h (by simp [paint,e])
  exact congrArg Prod.fst a

theorem from_alternating (P : I → Perm) (i j : I)
    (h : Alternates ((P i).symm.trans (P j))) :
    ∃ f, Rectangle (fun r => P r) i j f := by
  obtain ⟨u,hu⟩ := h
  let f (x : J) := (P i).symm (u.symm (evenPos x))
  have val (x : J) (b : Bool) :
      (u (paint (fun r => P r) i j f (x,b))).val =
      2*x.val + if b then 0 else 1 := by
    cases b
    · exact hu x
    · simp [paint,f,evenPos]
  refine ⟨f,?_⟩
  rintro ⟨x,b⟩ ⟨y,d⟩ e
  have a := congrArg (fun z => (u z).val) e
  rw [val,val] at a
  cases b <;> cases d <;> simp only [if_true,Bool.false_eq_true,if_false] at a <;>
    first | (exfalso; omega) | (have q : x = y := Fin.ext (by omega); rw [q])

theorem from_tables {s t : List Row} (a : Covers short s) (b : Covers long t)
    (d : dead 6 2 s = true) (e : dead 6 2 t = true)
    {L : I → I → I} (h : Square L) :
    ∃ i j, i ≠ j ∧ ∃ f, Rectangle L i j f := by
  let P (i : I) : Perm := Equiv.ofBijective (L i)
    (Finite.injective_iff_bijective.mp (h.1 i))
  have sep : Separated P := fun _ _ ne x eq => ne (h.2 x eq)
  by_contra bad
  have no : ∀ i j, i ≠ j → ¬ Alternates ((P i).symm.trans (P j)) :=
    fun i j ne w => bad ⟨i,j,ne,from_alternating P i j w⟩
  exact (reduce_to_search s t a b sep no).elim (fun q => q d) (fun q => q e)

#print axioms from_tables
end Bounds811.Latin
