import ErdosGraph3.ParityPrism
import ErdosGraph3.ParityRaise

/-!
# Two compatible cones

After the prism, faces lie in the union of two subcomplexes. Each
has a cone vertex. On their intersection both vertices can be used
together. A correction on one piece glues the two primitives.
-/

namespace Bounds1013.Parity
variable {X Y : Type} {n : ℕ} {P C E : List X → Prop} {Q : List Y → Prop}

def Down (P : List X → Prop) : Prop := ∀ ⦃s t⦄, s ⊆ t → P t → P s

theorem two_cones (v : X → Y) (a b : Y) (hc : Down C) (he : Down E)
    (hp : Down P) (cover : ∀ l, P l → C l ∨ E l)
    (hb : ∀ l, P l → C l → Q (b::l.map v))
    (ha : ∀ l, P l → E l → Q (a::l.map v))
    (hab : ∀ l, P l → C l → E l → Q (a::b::l.map v))
    (f : Co Y) (hf : ∀ l, Q l → l.length = n+1 → D f l = 0) :
    ∃ t, ∀ l, P l → l.length = n → D t l = f (l.map v) := by
  classical
  let A : Co X := fun l => f (a::l.map v)
  let B : Co X := fun l => f (b::l.map v)
  let W : Co X := fun l => f (a::b::l.map v)
  let t : Co X := fun l => if C l then B l else A l + D W l
  have compatible : ∀ s, P s → E s → s.length+1 = n → t s = A s + D W s := by
    intro s ps es hs
    by_cases cs : C s
    · have h := hf _ (hab s ps cs es) (by simp [hs])
      have hw : D W s = D (fun r => f (a::b::r)) (s.map v) :=
        D_map v (fun r => f (a::b::r)) s
      rw [D_cons, D_cons (fun r => f (a::r)), ← hw] at h
      change B s + (A s + D W s) = 0 at h
      rw [show t s = B s from if_pos cs, ← zero_add (A s + D W s), ← h, cancel']
    · exact if_neg cs
  refine ⟨t,?_⟩
  intro l pl len
  have cone : ∀ y, Q (y::l.map v) → D (fun s => f (y::s.map v)) l = f (l.map v) := by
    intro y hy
    have h := hf _ hy (by simp [len])
    rw [D_cons] at h
    rw [D_map v (fun r => f (y::r)),← zero_add (f (l.map v)),← h]
    rw [add_comm _ (D _ _),cancel']
  rcases cover l pl with cl|el
  · have ht : D t l = D B l := D_congr fun s hs _ => if_pos (hc hs cl)
    exact ht.trans (cone b (hb _ pl cl))
  · have ht : D t l = D (fun s => A s + D W s) l :=
      D_congr fun s hs hn => compatible s (hp hs pl) (he hs el) (hn.trans len)
    rw [ht,D_add,D_twice,add_zero]
    exact cone a (ha _ pl el)

theorem null_of_cover (u v : X → Y) (a b : Y)
    (mix : ∀ l, P l → ∀ r : List Y, (∀ y ∈ r, y ∈ l.map u ∨ y ∈ l.map v) → Q r)
    (hc : Down C) (he : Down E) (hp : Down P) (cover : ∀ l, P l → C l ∨ E l)
    (hb : ∀ l, P l → C l → Q (b::l.map v))
    (ha : ∀ l, P l → E l → Q (a::l.map v))
    (hab : ∀ l, P l → C l → E l → Q (a::b::l.map v))
    (f : Co Y) (hf : ∀ l, Q l → l.length = n+1 → D f l = 0) :
    ∃ t, ∀ l, P l → l.length = n → D t l = f (l.map u) := by
  obtain ⟨t,ht⟩ := two_cones v a b hc he hp cover hb ha hab f hf
  refine ⟨fun l => prism u v f l + t l,?_⟩
  intro l pl len
  have hz := prism_zero u v (D f) l (fun s hs hn => hf s (mix l pl s hs) (by omega))
  have hd := prism_identity u v f l
  rw [hz, add_zero] at hd
  rw [D_add, ht l pl len, hd, cancel']

#print axioms null_of_cover
end Bounds1013.Parity
