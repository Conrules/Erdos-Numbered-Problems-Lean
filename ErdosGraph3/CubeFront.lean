import ErdosGraph3.CubePressurePair

/-!
# A moving cut among the coordinates of a cube

The edge rule of a pivot may depend arbitrarily on the words on
the two sides, subject to permutation invariance within each side.
Mark a position when some rearrangement of its prefix has an
earlier right hit. This is a monotone event along the missing
coordinates of a word. It is invariant under rearranging either
side separately.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {i j a b : V} {x y : Finset V}
  {f : Rules V}

def pre (I : Finset V) (i : V) := I.filter (· < i)
def post (I : Finset V) (i : V) := I.filter (i < ·)

@[simp] theorem mem_pre : j ∈ pre I i ↔ j ∈ I ∧ j < i := mem_filter
@[simp] theorem mem_post : j ∈ post I i ↔ j ∈ I ∧ i < j := mem_filter

theorem pre_post (I : Finset V) (i : V) : Disjoint (pre I i) (post I i) :=
  disjoint_left.mpr fun _ h t => (mem_pre.mp h).2.asymm (mem_post.mp t).2

theorem Orbit.mono {B C : Finset V} (h : Orbit B x y) (t : B ⊆ C) : Orbit C x y :=
  fun p u => h p (fun a ha b hb => u a (t ha) b (t hb))

def Seen (I : Finset V) (f : Rules V) (i : V) (x : Finset V) :=
  ∃ y, Orbit (pre I i) x y ∧ ∃ a ∈ pre I i, a ∉ y ∧ f a y = 1 ∧ f a (insert i y) = 1

theorem Seen.pre_iff (u : Orbit (pre I i) x y) : Seen I f i x ↔ Seen I f i y :=
  ⟨fun ⟨z,g,t⟩ => ⟨z,u.symm.trans g,t⟩,fun ⟨z,g,t⟩ => ⟨z,u.trans g,t⟩⟩

theorem Seen.post_move (h : SideSymmetric I f) (hi : i ∈ I)
    (u : Orbit (post I i) x y) (t : Seen I f i x) : Seen I f i y := by
  obtain ⟨z,g,a,ha,na,p,q⟩ := t
  obtain ⟨w,r,s⟩ := Orbit.commute (pre_post I i) g u
  have e := mem_pre.mp ha
  let A : Block I := ⟨i,∅,post I i,hi,by simp,fun _ m => mem_post.mp m⟩
  have v : A.axes = post I i := by simp [Block.axes,A]
  have l : ∀ b ∈ A.axes, a < b := fun b hb =>
    e.2.trans (mem_post.mp (v ▸ hb)).2
  refine ⟨w,s,a,ha,mt (r.outside (disjoint_left.mp (pre_post I i) ha)).mpr na,?_⟩
  exact stable_pair h A e.1 (show i ∉ A.axes by rw [v]; simp)
    (fun b hb c hc => .inr ⟨l b hb,l c hc⟩) (v.symm ▸ r) p q

theorem Seen.post_iff (h : SideSymmetric I f) (hi : i ∈ I)
    (u : Orbit (post I i) x y) : Seen I f i x ↔ Seen I f i y :=
  ⟨Seen.post_move h hi u,Seen.post_move h hi u.symm⟩

theorem Seen.mono (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I)
    (lt : i < j) (ni : i ∉ x) (nj : j ∉ x) (t : Seen I f i x) : Seen I f j x := by
  obtain ⟨y,u,a,ha,na,p,q⟩ := t
  have e := mem_pre.mp ha
  have k : pre I i ⊆ pre I j := fun _ v => mem_pre.mpr
    ⟨(mem_pre.mp v).1,(mem_pre.mp v).2.trans lt⟩
  have m := mt (u.outside (show i ∉ pre I i by simp)).mpr ni
  have n := mt (u.outside (show j ∉ pre I i by simp [lt.not_gt])).mpr nj
  have r := h a e.1 i hi j hj (.inr ⟨e.2,e.2.trans lt⟩) y m n
  exact ⟨y,u.mono k,a,k ha,na,p,r.symm.trans q⟩

theorem Seen.blocks (h : SideSymmetric I f) (q : SquareFree I f) (hi : i ∈ I)
    (ha : a ∈ pre I i) (t : Seen I f i x) (m : hitAt f i a x) : False := by
  obtain ⟨y,u,b,hb,nb,r,s⟩ := t
  obtain ⟨ni,na,z,v⟩ := m
  have e := mem_pre.mp hb
  have l := mem_pre.mp ha
  have ny := mt (u.outside (show i ∉ pre I i by simp)).mpr ni
  have p : f i x = f i y := by
    refine (u (fun w => f i x = f i w) ?_).mp rfl
    intro c hc d hd w nc nd
    dsimp only
    rw [h i hi c (mem_pre.mp hc).1 d (mem_pre.mp hd).1
      (.inl ⟨(mem_pre.mp hc).2,(mem_pre.mp hd).2⟩) w nc nd]
  have w : f i (insert b y) = 1 := by
    have t : ∀ c ∈ pre I i, c ∉ y → f i (insert c y) = 1 := by
      refine (u (fun w => ∀ c ∈ pre I i, c ∉ w → f i (insert c w) = 1) ?_).mp ?_
      · intro c hc d hd w nc nd
        have aux (a b : V) (ha : a ∈ pre I i) (hb : b ∈ pre I i)
            (na : a ∉ w) (nb : b ∉ w)
            (m : ∀ c ∈ pre I i, c ∉ insert a w → f i (insert c (insert a w)) = 1) :
            ∀ c ∈ pre I i, c ∉ insert b w → f i (insert c (insert b w)) = 1 := by
          intro z hz nz
          by_cases r : a = b
          · subst b
            exact m z hz nz
          have e := m b hb (by simp [Ne.symm r,nb])
          rw [insert_comm] at e
          have z' := h i hi a (mem_pre.mp ha).1 z (mem_pre.mp hz).1
            (.inl ⟨(mem_pre.mp ha).2,(mem_pre.mp hz).2⟩) (insert b w) (by simp [r,na]) nz
          exact z'.symm.trans e
        exact ⟨aux c d hc hd nc nd,aux d c hd hc nd nc⟩
      · intro c hc nc
        exact (h i hi a l.1 c (mem_pre.mp hc).1 (.inl ⟨l.2,(mem_pre.mp hc).2⟩) x na nc).symm.trans v
    exact t b hb nb
  exact q b e.1 i hi e.2 y nb ny r s (p.symm.trans z) w

#print axioms Seen.post_iff
#print axioms Seen.mono
#print axioms Seen.blocks
end Bounds86
