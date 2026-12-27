import ErdosGraph3.TwelveChange
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Image

/-!
# Transporting completions under point and colour permutations
-/

namespace Bounds811.Twelve
open Finset
variable {g u v : J → I}

def cells : List (R × J) :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),
   (2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]

theorem in_cells (p : R × J) : p ∈ cells := by
  rcases p with ⟨i,j⟩
  revert i j
  decide +kernel

def test (g u v : J → I) := decide ((cells.map (board g u v)).Nodup)

theorem of_test (h : test g u v) : Full g u v := by
  intro p q he
  exact List.inj_on_of_nodup_map (of_decide_eq_true h) (in_cells p) (in_cells q) he

theorem Full.map (h : Full g u v) (A : Change) :
    Full (A.t ∘ g) (A.p ∘ u) (A.p ∘ v) := by
  have e (x : R × J) :
      board (A.t ∘ g) (A.p ∘ u) (A.p ∘ v) x = A.t (board g u v x) := by
    rcases x with ⟨i,j⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [A.law]
  intro p q he
  rw [e,e] at he
  exact h (A.t.injective he)

def rename (A : Change) (q : Tail I) : Tail I := (A.p ∘ q.1,A.p ∘ q.2)

theorem rename_inj (A : Change) : Function.Injective (rename A) := by
  intro p q h
  exact Prod.ext (funext fun i => A.p.injective (congrFun (congrArg Prod.fst h) i))
    (funext fun i => A.p.injective (congrFun (congrArg Prod.snd h) i))

variable {a b c : I}

theorem Fits.map {q : Tail I} (h : Fits a b c q) (A : Change) :
    Fits (A.p a) (A.p b) (A.t c) (rename A q) := by
  have e : A.t ∘ first a c q = first (A.p a) (A.t c) (rename A q) := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [first,rename,A.law]
  have d : A.p ∘ join b q.2 = join (A.p b) (rename A q).2 := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [rename]
  have z := Full.map h A
  rw [e,d] at z
  exact z

def Many (a b c : I) (k : ℕ) : Prop :=
  ∃ S : Finset (Tail I), k ≤ #S ∧ ∀ q ∈ S, Fits a b c q

theorem Many.map {k : ℕ} (h : Many a b c k) (A : Change) :
    Many (A.p a) (A.p b) (A.t c) k := by
  classical
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S.image (rename A),by rwa [card_image_of_injective _ (rename_inj A)],?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact (hs p hp).map A

theorem Many.pull {k : ℕ} (A : Change) (h : Many (A.p a) (A.p b) (A.t c) k) :
    Many a b c k := by
  simpa [Change.flip] using h.map A.flip

#print axioms of_test
#print axioms Many.pull
end Bounds811.Twelve
