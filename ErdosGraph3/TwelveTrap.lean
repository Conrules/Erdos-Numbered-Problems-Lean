import ErdosGraph3.TwelveTransport

/-!
# Certificates for closing a partial extra row

A node asks for the colour of the proposed row at a column.
All twelve answers must be covered. A leaf either exhibits a
repeated colour or gives three columns followed by three old
rows completing a rainbow array. No information about unasked
columns may be used at a leaf.
-/

namespace Bounds811.Twelve

def Found (π : I → I) : Prop := ∃ u v : J → I, Full (π ∘ v) u v

abbrev State := I → Option I

def put (s : State) (i c : I) : State := fun j => if j = i then some c else s j

def Agrees (π : I → I) (s : State) : Prop :=
  ∀ i c, s i = some c → π i = c

variable {π : I → I} {s : State}

theorem Agrees.assign (h : Agrees π s) (i : I) : Agrees π (put s i (π i)) := by
  intro j a ha
  unfold put at ha
  split at ha
  next e => rw [e]; exact Option.some.inj ha
  next => exact h j a ha

inductive Tree
  | twice (i j : I)
  | close (i j k a b c : I)
  | ask (i : I) (branch : I → Tree)

def closes (s : State) (i j k a b c : I) : Bool :=
  match s i, s j, s k with
  | some x, some y, some z => test ![x,y,z] ![a,b,c] ![i,j,k]
  | _, _, _ => false

def Tree.check : Tree → State → Bool
  | .twice i j, s => decide (i ≠ j ∧ s i ≠ none ∧ s i = s j)
  | .close i j k a b c, s => closes s i j k a b c
  | .ask i branch, s => decide (∀ c : I, (branch c).check (put s i c) = true)

theorem of_closes {i j k a b c : I} (h : Agrees π s) (o : closes s i j k a b c) :
    Found π := by
  unfold closes at o
  split at o
  next x y z hi hj hk =>
    have e : π ∘ ![i,j,k] = ![x,y,z] := by
      funext r
      fin_cases r
      · exact h _ _ hi
      · exact h _ _ hj
      · exact h _ _ hk
    exact ⟨![a,b,c],![i,j,k],by rw [e]; exact of_test o⟩
  next => contradiction

theorem Tree.sound {T : Tree} (ok : T.check s) (h : Agrees π s)
    (hp : Function.Injective π) : Found π := by
  induction T generalizing s with
  | twice i j =>
    rw [check,decide_eq_true_eq] at ok
    obtain ⟨ne,ha,he⟩ := ok
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ha
    exact (ne (hp ((h i x hx).trans (h j x (he.symm.trans hx)).symm))).elim
  | close i j k a b c => exact of_closes h ok
  | ask i branch ih =>
    rw [check,decide_eq_true_eq] at ok
    exact ih (π i) (ok _) (h.assign i)

def start (a : I) : State := put (put (fun _ => none) 11 11) 0 a

theorem starting {a : I} (hx : π 11 = 11) (hy : π 0 = a) : Agrees π (start a) := by
  have emp : Agrees π (fun _ => none) := by intro i c h; contradiction
  simpa only [hx,hy,start] using (emp.assign 11).assign 0

#print axioms Tree.sound
end Bounds811.Twelve
