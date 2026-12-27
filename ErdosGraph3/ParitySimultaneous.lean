import ErdosGraph3.ParityPattern

/-!
# The obstruction increases under a simultaneous lift

Move just the positive plain vertices. With no positive mark we
can use the common cone. A positive mark forces a unique label
on that side. Its cone is compatible with every vertex present.
The proof of many_cones takes care of all intersections.
-/

namespace Bounds1013.Parity.Pattern
variable {I V : Type} (L : Pattern I V)

def keep (x : Signed V) : Signed L.Nodes := (x.1, L.old x.2)

noncomputable def move (x : Signed V) : Signed L.Nodes := by
  classical
  exact if h : x.1 = true ∧ L.mark x.2 = none then
    (x.1,L.copy ⟨x.2,h.2⟩)
  else L.keep x

theorem preserved {x : Signed V} {y : Signed L.Nodes}
    (h : L.keep x = y ∨ L.move x = y) :
    y.1 = x.1 ∧ L.lift.mark y.2 = L.mark x.2 ∧
      ∀ i, L.lift.far i y.2 = L.far i x.2 := by
  rcases h with rfl|rfl
  · exact ⟨rfl,rfl,fun _ => rfl⟩
  · unfold move
    split
    next hx => exact ⟨rfl,hx.2.symm,fun _ => rfl⟩
    next => exact ⟨rfl,rfl,fun _ => rfl⟩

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
  · intro x hx k h y hy eq
    obtain ⟨i,hi,ei⟩ := pull x hx
    obtain ⟨j,hj,ej⟩ := pull y hy
    rw [(L.preserved ei).1,(L.preserved ej).1] at eq
    rw [(L.preserved ei).2.1] at h
    rw [(L.preserved ej).2.2]
    exact hl.2 i hi k h j hj eq

def Accept (i : V) (x : Signed V) : Prop :=
  (x.1 = true → L.G.Adj i x.2) ∧ (x.1 = false → ∀ k, L.mark x.2 = some k → L.far k i)

theorem add_tip (i : V) (hi : L.mark i = none) (l : Word V) (hl : L.face l)
    (ha : ∀ x ∈ l, L.Accept i x) : L.face ((false,i)::l) := by
  constructor
  · intro x hx y hy hn
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · exact (hn rfl).elim
    · exact (ha _ hy).1 (by simpa using hn)
    · exact ((ha _ hx).1 (by simpa using hn)).symm
    · exact hl.1 _ hx _ hy hn
  · intro x hx k hs y hy eq
    rcases List.mem_cons.mp hx with rfl|hx
    · have := hi.symm.trans hs
      contradiction
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (ha _ hx).2 eq k hs
    · exact hl.2 _ hx k hs _ hy eq

def Center (l : Word V) : Prop :=
  ∀ x ∈ l, x.1 = true → L.mark x.2 = none

def Region (i : I) (l : Word V) : Prop :=
  ∀ x ∈ l, (x.1 = true → L.far i x.2) ∧ (x.1 = false → L.mark x.2 ≠ some i)

theorem center_down : Down L.Center :=
  fun _ _ h hs x hx => hs x (h hx)

theorem region_down (i : I) : Down (L.Region i) :=
  fun _ _ h hs x hx => hs x (h hx)

theorem cover (l : Word V) (hl : L.face l) : L.Center l ∨ ∃ i, L.Region i l := by
  by_cases h : L.Center l
  · exact Or.inl h
  unfold Center at h
  push Not at h
  obtain ⟨x,hx,ht,hm⟩ := h
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hm
  right
  refine ⟨i,?_⟩
  intro y hy
  refine ⟨fun hp => hl.2 x hx i hi y hy (ht.trans hp.symm),?_⟩
  intro hf hs
  exact L.separate hi (hl.1 x hx y hy (by simp [ht,hf])) (L.member hs)

theorem separate_regions (l : Word V) (h : ¬L.Center l)
    (i j : I) (hi : L.Region i l) (hj : L.Region j l) : i = j := by
  unfold Center at h
  push Not at h
  obtain ⟨x,hx,ht,hm⟩ := h
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp hm
  exact (L.unique ((hi x hx).1 ht) hk).trans (L.unique ((hj x hx).1 ht) hk).symm

abbrev point (p : Option I) : Signed L.Nodes := (false,L.tip p)

theorem central (l : Word V) (hl : L.face l) (hc : L.Center l) :
    L.lift.face (L.point none :: l.map L.move) := by
  apply L.lift.add_tip (L.tip none) rfl _ (L.mix l hl _ (fun _ h => Or.inr h))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have eq := (L.preserved (x := x) (Or.inr rfl : L.keep x = L.move x ∨ _)).1
  constructor
  · rw [eq]
    intro ht
    rw [move,dif_pos ⟨ht,hc _ hx ht⟩]
    exact trivial
  · exact fun _ _ _ he => by contradiction

theorem peripheral (i : I) (l : Word V) (he : L.Region i l) :
    ∀ y ∈ l.map L.move, L.lift.Accept (L.tip (some i)) y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨eq,hm,_⟩ := L.preserved (x := x) (Or.inr rfl : L.keep x = L.move x ∨ _)
  constructor
  · rw [eq]
    intro ht
    have hf := (he x hx).1 ht
    cases hv : L.mark x.2 with
    | none =>
      rw [move,dif_pos ⟨ht,hv⟩]
      exact hf
    | some j =>
      rw [move,dif_neg (by simp [hv])]
      change L.mark x.2 = some i
      exact hv.trans (congrArg some (L.unique hf hv).symm)
  · rw [eq,hm]
    intro ht j hj
    change some i ≠ some j
    exact fun h => (he x hx).2 ht (hj.trans h.symm)

theorem outer (i : I) (l : Word V) (hl : L.face l) (he : L.Region i l) :
    L.lift.face (L.point (some i) :: l.map L.move) :=
  L.lift.add_tip _ rfl _ (L.mix l hl _ (fun _ h => Or.inr h)) (L.peripheral i l he)

theorem joint (i : I) (l : Word V) (hl : L.face l) (hc : L.Center l) (he : L.Region i l) :
    L.lift.face (L.point (some i) :: L.point none :: l.map L.move) := by
  apply L.lift.add_tip (L.tip (some i)) rfl _ (L.central l hl hc)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact ⟨fun h => by contradiction,fun _ _ h => by contradiction⟩
  exact L.peripheral i l he y hy

theorem height {n : ℕ} (h : Height L.face n) : Height L.lift.face (n+1) := by
  refine h.raise L.keep L.lift.reflect (fun l hl => L.mix l hl _ (fun _ h => Or.inl h)) ?_ ?_
  · intro l
    simp [turn,List.map_map,Function.comp_def,opp,keep]
  · exact many_cones L.keep L.move (fun i => L.point (some i)) (L.point none) L.mix
      L.center_down L.region_down L.down L.cover L.separate_regions L.central L.outer L.joint

#print axioms height
end Bounds1013.Parity.Pattern
