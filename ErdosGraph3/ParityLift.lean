import ErdosGraph3.ParityFrame

/-!
# Stability of the restricted obstruction

In the lift, S is unchanged, A consists of A, its shadows and
the first tip, and B consists of B, its shadows and the second tip.
Thus the same invariant can be used again after each lift.
-/

namespace Bounds1013.Parity.Frame
open Zone
variable {V : Type} (L : Frame V)

def keep (x : Signed V) : Signed L.Nodes := (x.1, L.old x.2)

def move (x : Signed V) : Signed L.Nodes :=
  if h : x.1 = true ∧ L.tag x.2 ≠ S then
    (x.1,L.copy ⟨x.2,h.2⟩)
  else L.keep x

theorem preserved {x : Signed V} {y : Signed L.Nodes}
    (h : L.keep x = y ∨ L.move x = y) :
    y.1 = x.1 ∧ L.lift.tag y.2 = L.tag x.2 := by
  rcases h with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · unfold move
    split <;> exact ⟨rfl,rfl⟩

theorem kept_edge (x y : Signed V) (hne : x.1 ≠ y.1) (ha : L.G.Adj x.2 y.2)
    {p q : Signed L.Nodes} (hp : L.keep x = p ∨ L.move x = p)
    (hq : L.keep y = q ∨ L.move y = q) : L.lift.G.Adj p.2 q.2 := by
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
    simp only [move,keep]
  all_goals try split_ifs
  all_goals first | exact ha | grind

theorem mix (l : Word V) (hl : L.face l) (r : Word L.Nodes)
    (hr : ∀ y ∈ r, y ∈ l.map L.keep ∨ y ∈ l.map L.move) : L.lift.face r := by
  have pull : ∀ y ∈ r, ∃ x ∈ l, L.keep x = y ∨ L.move x = y := by
    intro y hy
    rcases hr y hy with h|h
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact ⟨x,hx,Or.inl eq⟩
    · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact ⟨x,hx,Or.inr eq⟩
  constructor
  · intro x hx y hy hn
    obtain ⟨i,hi,ei⟩ := pull x hx
    obtain ⟨j,hj,ej⟩ := pull y hy
    rw [(L.preserved ei).1,(L.preserved ej).1] at hn
    exact L.kept_edge i j hn (hl.1 i hi j hj hn) ei ej
  · intro x hx h y hy eq
    obtain ⟨i,hi,ei⟩ := pull x hx
    obtain ⟨j,hj,ej⟩ := pull y hy
    rw [(L.preserved ei).1,(L.preserved ej).1] at eq
    rw [(L.preserved ei).2] at h
    rw [(L.preserved ej).2]
    exact hl.2 i hi h j hj eq

def Accept (i : V) (x : Signed V) : Prop :=
  (x.1 = true → L.G.Adj i x.2) ∧ (x.1 = false → L.tag x.2 = S → L.tag i ≠ A)

theorem add_tip (i : V) (hi : L.tag i ≠ S) (l : Word V) (hl : L.face l)
    (ha : ∀ x ∈ l, L.Accept i x) : L.face ((false,i)::l) := by
  constructor
  · intro x hx y hy hn
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · exact (hn rfl).elim
    · exact (ha _ hy).1 (by simpa using hn)
    · exact ((ha _ hx).1 (by simpa using hn)).symm
    · exact hl.1 _ hx _ hy hn
  · intro x hx hs y hy eq
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (hi hs).elim
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (ha _ hx).2 eq hs
    · exact hl.2 _ hx hs _ hy eq

def Scope (p : Bool) (l : Word V) : Prop :=
  ∀ x ∈ l, L.lift.Accept (L.tip p) (L.move x)

theorem scope_down (p : Bool) : Down (L.Scope p) :=
  fun _ _ h hs x hx => hs x (h hx)

theorem cover (l : Word V) (hl : L.face l) : L.Scope false l ∨ L.Scope true l := by
  by_cases h : ∃ i ∈ l, i.1 = true ∧ L.tag i.2 = S
  · obtain ⟨i,hi,ht,hs⟩ := h
    right
    intro x hx
    obtain ⟨hx1,hx2⟩ := L.preserved (x := x) (Or.inr rfl : L.keep x = L.move x ∨ _)
    constructor
    · rw [hx1]
      intro hp
      have hn := hl.2 i hi hs x hx (ht.trans hp.symm)
      by_cases he : L.tag x.2 = S
      · rw [move,dif_neg (by simp [he])]
        exact ⟨rfl,he⟩
      · rw [move,dif_pos ⟨hp,he⟩]
        exact Or.inr (by cases hv : L.tag x.2 <;> simp_all)
    · rw [hx1,hx2]
      intro hn he
      have ha := L.touches (hl.1 i hi x hx (by simp [ht,hn])) hs
      rw [he] at ha
      contradiction
  · left
    intro x hx
    constructor
    · intro hx1
      have hp := (L.preserved (x := x) (Or.inr rfl : L.keep x = L.move x ∨ _)).1.symm.trans hx1
      have he : L.tag x.2 ≠ S := fun he => h ⟨x,hx,hp,he⟩
      rw [move,dif_pos ⟨hp,he⟩]
      exact Or.inl rfl
    · exact fun _ _ => by change B ≠ A; decide

abbrev point (p : Bool) : Signed L.Nodes := (false,L.tip p)

theorem cone (p : Bool) (l : Word V) (hl : L.face l) (hs : L.Scope p l) :
    L.lift.face (L.point p :: l.map L.move) := by
  apply L.lift.add_tip (L.tip p) (by cases p <;> simp [lift,label,tip]) _ (L.mix l hl _ (fun _ h => Or.inr h))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact hs x hx

theorem joint (l : Word V) (hl : L.face l) (hb : L.Scope false l) (ha : L.Scope true l) :
    L.lift.face (L.point true :: L.point false :: l.map L.move) := by
  apply L.lift.add_tip (L.tip true) (by change A ≠ S; decide) _ (L.cone false l hl hb)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact ⟨fun h => by contradiction,fun _ h => by contradiction⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact ha x hx

theorem height {n : ℕ} (h : Height L.face n) : Height L.lift.face (n+1) := by
  refine h.raise L.keep L.lift.reflect (fun l hl => L.mix l hl _ (fun _ h => Or.inl h)) ?_ ?_
  · intro l
    simp [turn,List.map_map,Function.comp_def,opp,keep]
  · exact null_of_cover L.keep L.move (L.point true) (L.point false) L.mix
      (L.scope_down false) (L.scope_down true) L.down L.cover (L.cone false)
      (L.cone true) L.joint

#print axioms height
end Bounds1013.Parity.Frame
