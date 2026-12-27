import ErdosGraph3.ParityCones

/-!
# A family of cones with a common central cone

Every peripheral piece has its own cone vertex. Two different
peripheral pieces can meet only inside the central piece. On that
intersection both cone vertices can be used. The correction gives
a single primitive on the entire complex, over the field of order 2.
-/

namespace Bounds1013.Parity
variable {X Y I : Type} {P C : List X → Prop} {E : I → List X → Prop}
  {Q : List Y → Prop} {n : ℕ}

theorem many_cones (u v : X → Y) (a : I → Y) (b : Y)
    (mix : ∀ l, P l → ∀ r : List Y, (∀ y ∈ r, y ∈ l.map u ∨ y ∈ l.map v) → Q r)
    (hc : Down C) (he : ∀ i, Down (E i)) (hp : Down P)
    (cover : ∀ l, P l → C l ∨ ∃ i, E i l)
    (sep : ∀ l, ¬ C l → ∀ i j, E i l → E j l → i = j)
    (hb : ∀ l, P l → C l → Q (b::l.map v))
    (ha : ∀ i l, P l → E i l → Q (a i::l.map v))
    (hab : ∀ i l, P l → C l → E i l → Q (a i::b::l.map v))
    (f : Co Y) (hf : ∀ l, Q l → l.length = n+1 → D f l = 0) :
    ∃ t, ∀ l, P l → l.length = n → D t l = f (l.map u) := by
  classical
  let A (i : I) : Co X := fun l => f (a i::l.map v)
  let B : Co X := fun l => f (b::l.map v)
  let W (i : I) : Co X := fun l => f (a i::b::l.map v)
  let R (i : I) : Co X := fun l => A i l + D (W i) l
  let t : Co X := fun l => if C l then B l else
    if h : ∃ i, E i l then R h.choose l else 0
  have compatible : ∀ i s, P s → E i s → s.length+1 = n → t s = R i s := by
    intro i s ps es hs
    by_cases cs : C s
    · have h := hf _ (hab i s ps cs es) (by simp [hs])
      have hw : D (W i) s = D (fun r => f (a i::b::r)) (s.map v) :=
        D_map v (fun r => f (a i::b::r)) s
      rw [D_cons,D_cons (fun r => f (a i::r)),← hw] at h
      change B s + R i s = 0 at h
      rw [show t s = B s from if_pos cs, ← zero_add (R i s), ← h,cancel']
    · have ex : ∃ j, E j s := ⟨i,es⟩
      have eq := sep s cs ex.choose i ex.choose_spec es
      dsimp only [t]
      rw [if_neg cs,dif_pos ex,eq]
  have cone : ∀ l : List X, l.length = n → ∀ y, Q (y::l.map v) →
      D (fun s => f (y::s.map v)) l = f (l.map v) := by
    intro l len y hy
    have h := hf _ hy (by simp [len])
    rw [D_cons] at h
    rw [D_map v (fun r => f (y::r)),← zero_add (f (l.map v)),← h]
    rw [add_comm _ (D _ _),cancel']
  refine ⟨fun l => prism u v f l + t l,?_⟩
  intro l pl len
  have hzero := prism_zero u v (D f) l (fun s hs hn => hf s (mix l pl s hs) (by omega))
  have hd := prism_identity u v f l
  rw [hzero,add_zero] at hd
  have ht : D t l = f (l.map v) := by
    rcases cover l pl with cl|⟨i,el⟩
    · have hu : D t l = D B l := D_congr fun s hs _ => if_pos (hc hs cl)
      exact hu.trans (cone l len b (hb _ pl cl))
    · have hu : D t l = D (R i) l :=
        D_congr fun s hs hn => compatible i s (hp hs pl) (he i hs el) (hn.trans len)
      rw [hu,show R i = (fun s => A i s + D (W i) s) from rfl,D_add,D_twice,add_zero]
      exact cone l len (a i) (ha i _ pl el)
  rw [D_add, ht, hd, cancel']

#print axioms many_cones
end Bounds1013.Parity
