import ErdosGraph3.FourNormalize

/-!
# The pointwise four-vertex inequality

The first eight orderings preserve the partition xy | zw, up to swapping
its parts. The other two cosets use xz | yw and xw | yz. All integer
comparisons are made by reduction in the kernel.
-/

namespace Bounds811.Four

abbrev Form := C → C → C → C → C → C → ℤ

def left (F : Form) : Form := fun a b c d e f => F a d e b c f
def right (F : Form) : Form := fun a b c d e f => F a c b e d f
def mid (F : Form) : Form := fun a b c d e f => F b a c d f e
def turn (F : Form) : Form := mid (left (right (mid F)))

def plus (F G : Form) : Form := fun a b c d e f => F a b c d e f + G a b c d e f
def twice (F : Form) : Form := plus F (left F)
def four (F : Form) : Form := plus (twice F) (right (twice F))
def eight (F : Form) : Form := plus (four F) (turn (four F))
def allOrders (F : Form) : Form :=
  plus (eight F) (plus (mid (eight F)) (right (mid (eight F))))

def rainbow : Form := fun a b c d e f => if [a,b,c,d,e,f].Nodup then 1 else 0

def ok (a b c d e f : C) : Prop :=
  allOrders score a b c d e f ≤ 74197200*rainbow a b c d e f

theorem ok_perm (σ : Equiv.Perm C) (a b c d e f : C)
    (h : ok (σ a) (σ b) (σ c) (σ d) (σ e) (σ f)) : ok a b c d e f := by
  have r : rainbow (σ a) (σ b) (σ c) (σ d) (σ e) (σ f) = rainbow a b c d e f := by
    simp [rainbow]
  rw [ok,r] at h
  simp only [allOrders,eight,four,twice,turn,left,mid,right,plus,score_perm] at h
  exact h

set_option maxHeartbeats 4000000 in
private theorem check_all : ∀ (b : Fin 2) (c : Fin 3) (d : Fin 4) (e : Fin 5) (f : Fin 6),
    ok 0 (up (by decide) b) (up (by decide) c) (up (by decide) d)
      (up (by decide) e) (up (by decide) f) := by
  unfold ok
  decide +kernel

theorem pointwise (a b c d e f : C) :
    allOrders score a b c d e f ≤ 74197200*rainbow a b c d e f := by
  obtain ⟨σ,ha,hb,hc,hd,he,hf⟩ := normalize a b c d e f
  apply ok_perm σ
  have eq : σ a = 0 := le_antisymm ha (Fin.zero_le _)
  obtain ⟨i,hi⟩ := lowered _ _ hb
  obtain ⟨j,hj⟩ := lowered _ _ hc
  obtain ⟨k,hk⟩ := lowered _ _ hd
  obtain ⟨l,hl⟩ := lowered _ _ he
  obtain ⟨u,hu⟩ := lowered _ _ hf
  rw [eq,← hi,← hj,← hk,← hl,← hu]
  exact check_all i j k l u

#print axioms pointwise
end Bounds811.Four
