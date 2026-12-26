import ErdosGraph3.ParityCochain

/-!
# The colouring obstruction

Extend a cochain over a new colour, one sign at a time. Where
neither sign occurs the two formulas agree. This proves the
obstruction for lists of arbitrary length, including repetitions.
-/

namespace Bounds1013.Parity
open Bounds1011
variable {V : Type} (c : V → ℕ) {k : ℕ} {l t : Word V}

def Small (k : ℕ) (l : Word V) : Prop := ∀ x ∈ l, c x.2 < k

def Palette (k : ℕ) (l : Word V) : Prop :=
  Small c k l ∧ ∀ x ∈ l, ∀ y ∈ l, c x.2 = c y.2 → x.1 = y.1

def Away (k : ℕ) (b : Bool) (l : Word V) : Prop :=
  ∀ x ∈ l, c x.2 = k → x.1 ≠ b

variable {c}

theorem Palette.turn {k : ℕ} (h : Palette c k l) : Palette c k (Parity.turn l) := by
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h.1 a ha
  · intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact congrArg Bool.not (h.2 _ ha _ hb eq)

theorem Palette.sub (h : Palette c k l) (hs : t ⊆ l) : Palette c k t :=
  ⟨fun x hx => h.1 x (hs hx),fun x hx y hy => h.2 x (hs hx) y (hs hy)⟩

theorem Away.turn {b : Bool} (h : Away c k b l) : Away c k (!b) (Parity.turn l) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  intro he eq
  exact h a ha he (by simpa [opp] using eq)

theorem Away.sub {b : Bool} (h : Away c k b l) (hs : t ⊆ l) : Away c k b t :=
  fun x hx => h x (hs hx)

theorem Palette.sign (h : Palette c (k+1) l) : Away c k false l ∨ Away c k true l := by
  by_contra! bad
  obtain ⟨x,hx,he,hs⟩ := not_forall.mp bad.1 |>.imp fun _ h => by simpa using h
  apply bad.2
  intro y hy he'
  have ht := h.2 x hx y hy (he.trans he'.symm)
  simp [← ht,hs]

theorem Palette.shrink (h : Palette c (k+1) l)
    (h0 : Away c k false l) (h1 : Away c k true l) : Palette c k l := by
  refine ⟨?_,h.2⟩
  intro x hx
  apply Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (h.1 _ hx))
  intro he
  exact (Bool.eq_false_or_eq_true x.1).elim (h1 _ hx he) (h0 _ hx he)

theorem extension (c : V → ℕ) (k : ℕ) :
    ∃ f, f [] = (1 : Bit) ∧ Coherent (Palette c k) f ∧
      ∀ t, k < t.length → f t = 0 := by
  classical
  induction k with
  | zero =>
    refine ⟨fun l => if l = [] then 1 else 0, by simp, ?_, ?_⟩
    · rintro (_|⟨x,l⟩) hl
      · simp
      · exact (Nat.not_lt_zero _ (hl.1 x (by simp))).elim
    · rintro (_|⟨x,l⟩) h <;> simp_all
  | succ k ih =>
    obtain ⟨f,hf,hco,hzero⟩ := ih
    let u : Co (Signed V) := fun t => if Small c k t then f t else 0
    let w : Co (Signed V) := fun t => u (turn t)
    let g : Co (Signed V) := fun t => if Away c k false t then u t else w t + D w t
    have same : ∀ t, Palette c k t → u t = f t :=
      fun t ht => if_pos ht.1
    have step : ∀ t, Palette c k t → D u t = u t + u (turn t) := by
      intro t ht
      rw [same t ht,same _ ht.turn,← hco t ht]
      exact D_congr fun r hr _ => same r (ht.sub hr)
    have neg : ∀ t, Away c k false t → g t = u t := fun _ h => if_pos h
    have pos : ∀ t, Palette c (k+1) t → Away c k true t → g t = w t + D w t := by
      intro t ht hp
      by_cases hn : Away c k false t
      · rw [neg t hn]
        have hs : D w t = D u (turn t) := D_map opp u t
        rw [hs,step _ (ht.shrink hn hp).turn,turn_turn]
        exact (cancel _ _).symm
      · exact if_neg hn
    refine ⟨g, ?_, ?_, ?_⟩
    · simp [g,u,Away,Small,hf]
    · intro l hl
      rcases hl.sign with hn|hp
      · have h : D g l = D u l := D_congr fun t ht _ => neg t (hn.sub ht)
        rw [h, neg l hn, pos _ hl.turn hn.turn]
        have he : D w (turn l) = D u l := by
          simpa only [turn_turn] using (show D w (turn l) = D u (turn (turn l)) from
            D_map opp u (turn l))
        rw [he, show w (turn l) = u l by simp [w], cancel]
      · have h : D g l = D (fun t => w t + D w t) l :=
          D_congr fun t ht _ => pos t (hl.sub ht) (hp.sub ht)
        rw [h,D_add,D_twice,add_zero,pos _ hl hp,neg _ hp.turn]
        rw [show u (turn l) = w l from rfl, add_comm (w l),cancel']
    · intro t ht
      have hu : ∀ r, k < r.length → u r = 0 := by
        intro r hr
        simp [u,hzero r hr]
      have hw : ∀ r, k < r.length → w r = 0 :=
        fun r hr => hu _ (by simpa using hr)
      have h : D w t = 0 := D_vanish fun r _ hr => hw r (by omega)
      simp [g,h,hu t (by omega),hw t (by omega)]

theorem Height.needs {G : SimpleGraph V} {P : Word V → Prop}
    (h : Height P (k+1))
    (edges : ∀ l, P l → ∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → G.Adj x.2 y.2) :
    Needs G k := by
  intro d hd
  obtain ⟨f,hf,hco,hz⟩ := extension (fun v => (d v).val) k
  have ht : ∀ l, P l → Palette (fun v => (d v).val) k l := by
    intro l hl
    refine ⟨fun x _ => (d x.2).isLt,?_⟩
    intro x hx y hy he
    by_contra hne
    exact hd (edges l hl x hx y hy hne) (Fin.ext he)
  exact one_ne_zero (hf.symm.trans (h f (fun l hl => hco l (ht l hl)) (fun l _ => hz l)))

#print axioms extension
#print axioms Height.needs
end Bounds1013.Parity
