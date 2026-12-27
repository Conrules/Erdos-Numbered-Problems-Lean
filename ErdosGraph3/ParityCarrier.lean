import ErdosGraph3.ParityCones

/-!
# A cone chosen separately on each face

Each face admits a cone point after the prism move. A point
chosen on a larger face works on its subfaces as well. Several
such points may occur together. We build a primitive recursively
on the two lists of old vertices and auxiliary cone points.

All computations are in ZMod 2. Commutation of deletions in
different lists and cancellation of a double boundary replace
the uniqueness assumption on the cone from ParityManyCones.
-/

namespace Bounds1013.Parity
variable {X Y : Type}

theorem D_comm (F : List X → List Y → Bit) (l : List X) (s : List Y) :
    D (fun t => D (F t) s) l = D (fun w => D (fun t => F t w) l) s := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [D_cons,ih (fun t => F (x::t))]
    exact (D_add (F l) (fun w => D (fun t => F (x::t) w) l) s).symm

theorem D_append (f : Co X) (a b : List X) :
    D f (a++b) = D (fun z => f (z++b)) a + D (fun z => f (a++z)) b := by
  induction a generalizing f with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,D_cons,D_cons,ih,add_assoc]
    rfl

namespace Carrier
variable (v : X → Y) (c : List X → Y) (f : Co Y)

def T : ℕ → List Y → Co X
  | 0 => fun _ _ => 0
  | d+1 => fun z l => f (c l :: (z ++ l.map v)) + D (T d (c l :: z)) l

variable {P : List X → Prop} {Q : List Y → Prop} {n : ℕ}
  (A : List X → Y → Prop)

theorem contract (hp : Down P)
    (ha : ∀ l, P l → A l (c l))
    (sub : ∀ ⦃l s⦄, s ⊆ l → ∀ y, A l y → A s y)
    (hq : ∀ l, P l → ∀ z, (∀ y ∈ z, A l y) → Q (z ++ l.map v))
    (hf : ∀ l, Q l → l.length = n+1 → D f l = 0)
    (d : ℕ) (l : List X) (z : List Y) (pl : P l) (az : ∀ y ∈ z, A l y)
    (hd : l.length ≤ d) (hn : z.length + l.length = n) :
    D (fun w => T v c f (d+1) w l) z + D (T v c f d z) l = f (z ++ l.map v) := by
  induction d using Nat.strong_induction_on generalizing l z with
  | h d ih =>
    have ac : ∀ y ∈ c l :: z, A l y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ha l pl
      · exact az y hy
    have haux :
        D (fun w => D (T v c f d (c l :: w)) l) z + D (T v c f d z) l =
        D (fun s => f (c l :: (z ++ s.map v))) l := by
      rw [D_comm (fun w => T v c f d (c l :: w)), ← D_add]
      have hcomp : ∀ s : List X, s ⊆ l → s.length+1 = l.length →
          D (fun w => T v c f d (c l :: w) s) z + T v c f d z s =
            f (c l :: (z ++ s.map v)) + D (T v c f (d-1) (c l :: z)) s := by
        intro s hs hlen
        have h := ih (d-1) (by omega) s (c l::z) (hp hs pl)
          (fun y hy => sub hs y (ac y hy)) (by omega) (by simp only [List.length_cons]; omega)
        rw [show d-1+1=d by omega, D_cons, List.cons_append] at h
        rw [add_comm _ (T _ _ _ d z s), ← h, cancel']
      rw [D_congr hcomp,D_add,D_twice,add_zero]
    have hz := hf _ (hq l pl (c l::z) ac) (by simp [hn])
    rw [List.cons_append,D_cons,D_append,← D_map] at hz
    simp only [T]
    rw [D_add,add_assoc,haux,← zero_add (f (z ++ l.map v)),← hz]
    rw [add_comm (f _) _,cancel']

theorem primitive (hp : Down P)
    (ha : ∀ l, P l → A l (c l))
    (sub : ∀ ⦃l s⦄, s ⊆ l → ∀ y, A l y → A s y)
    (hq : ∀ l, P l → ∀ z, (∀ y ∈ z, A l y) → Q (z ++ l.map v))
    (hf : ∀ l, Q l → l.length = n+1 → D f l = 0) :
    ∃ t, ∀ l, P l → l.length = n → D t l = f (l.map v) := by
  refine ⟨T v c f n [],?_⟩
  intro l hl len
  simpa using contract v c f A hp ha sub hq hf n l [] hl (by simp) len.le (by simp [len])

theorem move (u : X → Y)
    (mix : ∀ l, P l → ∀ r : List Y, (∀ y ∈ r, y ∈ l.map u ∨ y ∈ l.map v) → Q r)
    (hp : Down P)
    (ha : ∀ l, P l → A l (c l))
    (sub : ∀ ⦃l s⦄, s ⊆ l → ∀ y, A l y → A s y)
    (hq : ∀ l, P l → ∀ z, (∀ y ∈ z, A l y) → Q (z ++ l.map v))
    (hf : ∀ l, Q l → l.length = n+1 → D f l = 0) :
    ∃ t, ∀ l, P l → l.length = n → D t l = f (l.map u) := by
  obtain ⟨t,ht⟩ := primitive v c f A hp ha sub hq hf
  refine ⟨fun l => prism u v f l + t l,?_⟩
  intro l pl len
  have hz := prism_zero u v (D f) l (fun s hs hn => hf s (mix l pl s hs) (by omega))
  have h := prism_identity u v f l
  rw [hz,add_zero] at h
  rw [D_add,ht _ pl len,h,cancel']

#print axioms primitive
#print axioms move
end Carrier
end Bounds1013.Parity
