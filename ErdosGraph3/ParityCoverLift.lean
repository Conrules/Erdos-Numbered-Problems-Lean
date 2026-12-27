import ErdosGraph3.ParityCover

/-!
# A lift whose marked groups can overlap

We move the plain positive vertices to their copies. When a
positive mark is present, any zone covering the positive side
works. Its group is apart from every group containing a negative
mark. With no positive mark the central tip is available.
-/

namespace Bounds1013.Parity.Cover
variable {I V : Type} (L : Cover I V)

def keep (x : Signed V) : Signed L.Nodes := (x.1, L.old x.2)

def move (x : Signed V) : Signed L.Nodes :=
  if h : x.1 = true ∧ L.plain x.2 = true then
    (x.1,L.copy ⟨x.2,h.2⟩)
  else L.keep x

theorem preserved {x : Signed V} {y : Signed L.Nodes}
    (h : L.keep x = y ∨ L.move x = y) :
    y.1 = x.1 ∧ ∀ i, L.lift.zone i y.2 = L.zone i x.2 := by
  rcases h with rfl|rfl
  · exact ⟨rfl,fun _ => rfl⟩
  · unfold move
    split <;> exact ⟨rfl,fun _ => rfl⟩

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
  · intro b
    obtain ⟨i,hi⟩ := hl.2 b
    refine ⟨i,?_⟩
    intro y hy eq
    obtain ⟨x,hx,e⟩ := pull y hy
    rw [(L.preserved e).1] at eq
    rw [(L.preserved e).2]
    exact hi _ hx eq

abbrev point (i : I) : Signed L.Nodes := (false,L.tip i)

def acceptable (l : Word V) (y : Signed L.Nodes) : Prop :=
  ∃ i, y = L.point i ∧ ∀ x ∈ l,
    (x.1 = true → L.zone i x.2) ∧
    (x.1 = false → L.plain x.2 = false → ∀ j, L.zone j x.2 → L.apart i j)

theorem sub ⦃l s : Word V⦄ (h : s ⊆ l) (y : Signed L.Nodes) :
    L.acceptable l y → L.acceptable s y := by
  rintro ⟨i,rfl,hi⟩
  exact ⟨i,rfl,fun x hx => hi x (h hx)⟩

theorem available (l : Word V) (hl : L.face l) : ∃ y, L.acceptable l y := by
  by_cases h : ∃ x ∈ l, x.1 = true ∧ L.plain x.2 = false
  · obtain ⟨x,hx,ht,hp⟩ := h
    obtain ⟨i,hi⟩ := hl.2 true
    refine ⟨_,i,rfl,?_⟩
    intro y hy
    refine ⟨hi _ hy,?_⟩
    intro hf hq j hj
    exact L.split hp (hi _ hx ht) hq hj (hl.1 _ hx _ hy (by simp [ht,hf]))
  · refine ⟨_, L.hub, rfl, ?_⟩
    intro x hx
    constructor
    · intro ht
      apply (L.central _).mpr
      exact Bool.eq_true_of_not_eq_false (fun hf => h ⟨x,hx,ht,hf⟩)
    · exact fun _ _ j _ => L.empty j

theorem attaches {l : Word V} {y : Signed L.Nodes} (hy : L.acceptable l y) :
    y.1 = false ∧ ∀ x ∈ l.map L.move, x.1 = true → L.lift.G.Adj y.2 x.2 := by
  obtain ⟨i,rfl,hi⟩ := hy
  refine ⟨rfl,?_⟩
  intro u hu ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  rw [(L.preserved (x:=x) (Or.inr rfl : L.keep x = L.move x ∨ _)).1] at ht
  have hs := (hi _ hx).1 ht
  cases hp : L.plain x.2 with
  | false =>
    rw [move,dif_neg (by simp [hp])]
    exact ⟨hp,hs⟩
  | true =>
    rw [move,dif_pos ⟨ht,hp⟩]
    exact hs

theorem cone (l : Word V) (hl : L.face l)
    (z : Word L.Nodes) (hz : ∀ y ∈ z, L.acceptable l y) :
    L.lift.face (z ++ l.map L.move) := by
  have he := L.mix l hl _ (fun _ h => Or.inr h)
  constructor
  · intro x hx y hy hn
    rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
    · rw [(L.attaches (hz _ hx)).1,(L.attaches (hz _ hy)).1] at hn
      contradiction
    · exact (L.attaches (hz _ hx)).2 y hy (by rw [(L.attaches (hz _ hx)).1] at hn; grind)
    · exact ((L.attaches (hz _ hy)).2 x hx (by rw [(L.attaches (hz _ hy)).1] at hn; grind)).symm
    · exact he.1 _ hx _ hy hn
  · intro b
    by_cases h : ∃ x ∈ l, x.1 = b ∧ L.plain x.2 = false
    · obtain ⟨x,hx,ht,hp⟩ := h
      obtain ⟨i,hi⟩ := hl.2 b
      refine ⟨i,?_⟩
      intro u hu eq
      rcases List.mem_append.mp hu with hu|hu
      · obtain ⟨j,rfl,hj⟩ := hz u hu
        exact (hj x hx).2 (ht.trans eq.symm) hp i (hi x hx ht)
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        have hu := L.preserved (x:=w) (Or.inr rfl : L.keep w = L.move w ∨ _)
        rw [hu.2]
        exact hi w hw (hu.1.symm.trans eq)
    · refine ⟨L.hub,?_⟩
      intro u hu eq
      rcases List.mem_append.mp hu with hu|hu
      · obtain ⟨j,rfl,_⟩ := hz u hu
        exact L.vacant j
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
        have hu := L.preserved (x:=w) (Or.inr rfl : L.keep w = L.move w ∨ _)
        rw [hu.2,L.central]
        exact Bool.eq_true_of_not_eq_false (fun hf => h ⟨w,hw,hu.1.symm.trans eq,hf⟩)

theorem height {n : ℕ} (h : Height L.face n) : Height L.lift.face (n+1) := by
  classical
  refine h.raise L.keep L.lift.reflect (fun l hl => L.mix l hl _ (fun _ h => Or.inl h)) ?_ ?_
  · intro l
    simp [turn,List.map_map,Function.comp_def,opp,keep]
  · intro f hf
    let c (l : Word V) : Signed L.Nodes :=
      if h : L.face l then (L.available l h).choose else L.point L.hub
    have ha : ∀ l, L.face l → L.acceptable l (c l) := by
      intro l hl
      simpa only [c,dif_pos hl] using (L.available l hl).choose_spec
    exact Carrier.move L.move c f L.acceptable L.keep L.mix L.down ha L.sub L.cone hf

#print axioms height
end Bounds1013.Parity.Cover
