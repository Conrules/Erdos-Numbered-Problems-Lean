import ErdosGraph3.SevenLeafCost
import ErdosGraph3.ForcingGrowthSeven

/-!
# A fixed pattern of t internally disjoint paths of length three

Use two endpoints and t ordered pairs of internal vertices.
The proof of the extremal estimate below concerns the length-three
case of the Faudree–Simonovits theta bound. For context see
Bukh and Tait, Turán numbers of theta graphs, arXiv:1804.10014.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

abbrev Vert (t : ℕ) := Bool ⊕ Fin t × Bool

def tag (j : Fin 3 × Fin t) : Sym2 (Vert t) :=
  ![s(Sum.inl false,Sum.inr (j.2,false)),s(Sum.inr (j.2,false),Sum.inr (j.2,true)),
    s(Sum.inr (j.2,true),Sum.inl true)] j.1

def theta (t : ℕ) : SimpleGraph (Vert t) := fromEdgeSet (Set.range tag)

lemma tag_inj : Function.Injective (tag (t := t)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  fin_cases i <;> fin_cases j <;> simp [tag] at h ⊢ <;> simp [h]

lemma tag_simple : Disjoint (Set.range (tag (t := t))) Sym2.diagSet := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  fin_cases i <;> simp [tag]

lemma theta_order (t : ℕ) : Fintype.card (Vert t) = 2+2*t := by
  simp [Vert,mul_comm]

lemma theta_size (t : ℕ) : (theta t).edgeSet.ncard = 3*t := by
  rw [theta,(edgeSet_eq_iff _ _).mpr ⟨rfl,tag_simple (t := t)⟩,Set.ncard_range_of_injective tag_inj]
  simp

def place (x y : V) (f : Fin t → V × V) : Vert t → V
  | .inl false => x
  | .inl true => y
  | .inr (i,false) => (f i).1
  | .inr (i,true) => (f i).2

def Route (G : SimpleGraph V) (x y : V) (p : V × V) :=
  G.Adj x p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj y p.2 ∧ p.1 ≠ y ∧ p.2 ≠ x

def Separate (p q : V × V) :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

lemma place_inj (xy : x ≠ y) {f : Fin t → V × V}
    (h : ∀ i, Route G x y (f i)) (s : ∀ i j, i ≠ j → Separate (f i) (f j)) :
    Function.Injective (place x y f) := by
  have v (i : Fin t) : x ≠ (f i).1 ∧ x ≠ (f i).2 ∧ y ≠ (f i).1 ∧
      y ≠ (f i).2 ∧ (f i).1 ≠ (f i).2 :=
    ⟨(h i).1.ne,(h i).2.2.2.2.symm,(h i).2.2.2.1.symm,(h i).2.2.1.ne,(h i).2.1.ne⟩
  unfold Separate at s
  rintro ((_ | _) | ⟨i,_ | _⟩) ((_ | _) | ⟨j,_ | _⟩) <;> simp [place] <;> grind

theorem routes_copy (xy : x ≠ y) (f : Fin t → V × V)
    (h : ∀ i, Route G x y (f i)) (s : ∀ i j, i ≠ j → Separate (f i) (f j)) :
    theta t ⊑ G := by
  refine isContained_iff_exists_le_comap.mpr ⟨⟨_,place_inj xy h s⟩,?_⟩
  rw [theta,fromEdgeSet_le]
  rintro _ ⟨⟨⟨i,j⟩,rfl⟩,_⟩
  fin_cases i
  · exact (h j).1
  · exact (h j).2.1
  exact (h j).2.2.1.symm

#print axioms theta_size
#print axioms place_inj
#print axioms routes_copy
end Bounds766.Theta
