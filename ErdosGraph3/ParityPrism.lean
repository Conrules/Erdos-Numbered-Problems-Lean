import ErdosGraph3.ParityCochain

/-!
# The prism identity on lists

The two vertex maps here will keep every vertex in place and
move the positive nonexceptional vertices to shadows, respectively.
-/

namespace Bounds1013.Parity
variable {X Y : Type} (u v : X → Y) (f g : Co Y)

def prism (f : Co Y) : Co X
  | [] => 0
  | x::l => f (u x::v x::l.map v) + prism (fun t => f (u x::t)) l

theorem prism_add (l : List X) :
    prism u v (fun t => f t + g t) l = prism u v f l + prism u v g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [prism]
    rw [ih (fun t => f (u x::t)) (fun t => g (u x::t))]
    ac_rfl

theorem prism_identity (l : List X) :
    D (prism u v f) l + prism u v (D f) l = f (l.map u) + f (l.map v) := by
  induction l generalizing f with
  | nil => simp [prism]
  | cons x l ih =>
    let fx : Co Y := fun t => f (u x::t)
    let fxy : Co Y := fun t => fx (v x::t)
    have h1 : D (prism u v f) (x::l) =
        prism u v f l + (D fxy (l.map v) + D (prism u v fx) l) := by
      rw [D_cons]
      change _ + D (fun t => fxy (t.map v) + prism u v fx t) l = _
      rw [D_add, D_map]
    have h2 : prism u v (D f) (x::l) =
        f (v x::l.map v) + (fx (l.map v) + D fxy (l.map v)) +
        (prism u v f l + prism u v (D fx) l) := by
      rw [← prism_add]
      rfl
    rw [h1,h2,List.map_cons,List.map_cons]
    have he := ih fx
    change _ = fx (l.map u) + _
    calc
      _ = (D (prism u v fx) l + prism u v (D fx) l) +
          (fx (l.map v) + f (v x::l.map v)) +
          (prism u v f l + prism u v f l) + (D fxy (l.map v) + D fxy (l.map v)) := by ac_rfl
      _ = _ := by rw [twice,twice,add_zero,add_zero,he,← add_assoc,cancel']

theorem prism_zero (l : List X)
    (h : ∀ t : List Y, (∀ y ∈ t, y ∈ l.map u ∨ y ∈ l.map v) →
      t.length = l.length+1 → f t = 0) : prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have h1 : f (u x::v x::l.map v) = 0 := by
      apply h
      · intro y hy
        simp only [List.mem_cons, List.map_cons] at hy ⊢
        tauto
      · simp
    rw [prism, h1, zero_add]
    apply ih
    intro t ht he
    apply h
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Or.inl (by simp)
      · have := ht y hy
        simp only [List.map_cons,List.mem_cons]
        tauto
    · simp [he]

#print axioms prism_identity
#print axioms prism_zero
end Bounds1013.Parity
