import ErdosGraph3.SplitGameCompose

/-!
# Lifting a move made after pruning

Lift all copies simultaneously through the embedding. If an
original incident branch was used more than once, its matched
branch is available just as often in a paid operation. For a
crossing we remove exactly one matched occurrence.
-/

namespace Bounds562.Game

open Tree Kids

variable {x y z u v : Tree} {a b c d e k i j : Nat} {l m n p r s t : Kids}

theorem realize {P : Nat → Tree → Prop} (l : Kids)
    (f : ∀ d x, Has l d x → ∃ e y, d ≤ e ∧ Below x y ∧ P e y) :
    ∃ m, Fits l m ∧ ∀ e y, Has m e y → P e y := by
  induction l using Kids.rec (motive_1 := fun _ => True) with
  | node => trivial
  | nil => exact ⟨nil,.empty _,fun _ _ z => False.elim z.empty⟩
  | cons d x l _ ih =>
    obtain ⟨m,h,j⟩ := ih (fun e y z => f e y (z.tail d x))
    obtain ⟨e,y,a,b,c⟩ := f d x (Has.head _ _ _)
    refine ⟨cons e y m,.add (.first _) a b h,?_⟩
    rintro i t ⟨_,u⟩
    cases u with
    | first => exact c
    | next _ _ p => exact j i t ⟨_,p⟩

theorem lift_grow (v : a ≤ b) (h : Fits l m) (g : Grow a l x) :
    ∃ y, Grow b m y ∧ Below x y := by
  induction g with
  | @root c n j _ ih =>
    let P := fun d x => Has m d x ∨ Grow b m x
    have f : ∀ d x, Has n d x → ∃ e y, d ≤ e ∧ Below x y ∧ P e y := by
      intro d x k
      by_cases u : Has l d x
      · obtain ⟨e,y,p,r,t⟩ := h.lookup u
        exact ⟨e,y,r,t,.inl p⟩
      obtain ⟨y,p,r⟩ := ih d x k u
      exact ⟨d,y,Nat.le_refl _,r,.inr p⟩
    obtain ⟨r,p,s⟩ := realize (P := P) n f
    exact ⟨node c r,.root (Nat.lt_of_lt_of_le j v)
      (fun e y i t => (s e y i).resolve_left t),.root (Nat.le_refl _) p⟩

theorem simulate (h : Below x y) (t : Move z x) : ∃ u, Move u y ∧ Below z u := by
  cases t with
  | spend g =>
    obtain ⟨b,m,rfl,v,j⟩ := h.out
    obtain ⟨u,k,s⟩ := lift_grow v j g
    exact ⟨u,.spend k,s⟩
  | cross p t =>
    obtain ⟨b,m,rfl,v,j⟩ := h.out
    obtain ⟨_,_,_,k,g,w,q⟩ := j.pick p
    obtain ⟨_,_,rfl,a,l⟩ := w.out
    exact ⟨_,.cross k (Nat.lt_of_lt_of_le t g),.root a
      (.add (.first _) (Nat.le_refl _) (.root v q) l)⟩

#print axioms lift_grow
#print axioms simulate
end Bounds562.Game
