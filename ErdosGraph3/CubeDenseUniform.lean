import ErdosGraph3.CubeDenseLift

/-!
# Uniform distribution over the four lines

The state's full support is immaterial. Invariance under the
two horizontal translations is enough. Each translation can
be implemented by one or two coordinate toggles even when
fewer than three directions are active.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

def Stable (n m : ℕ) (u : State) :=
  ∀ p : State → ℝ, (uniform (Fin n)).E (fun x => p (walk m x + u)) =
    (uniform (Fin n)).E (fun x => p (walk m x))

theorem bit_stable (m : ℕ) (i : Fin n) : Stable n m (inc m i) := by
  intro p
  simp_rw [← walk_flip]
  exact mean_toggle i (fun x => p (walk m x))

theorem Stable.plus {u v : State} (a : Stable n m u) (b : Stable n m v) :
    Stable n m (u+v) := by
  intro p
  simp only [← add_assoc]
  exact (a (fun y => p (y+v))).trans (b p)

theorem east_stable (hn : 3 ≤ n) (m : ℕ) : Stable n m east := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have v := bit_stable m j
  by_cases h : 1 < m
  · have t := (bit_stable m i).plus v
    have a : inc m i = step 0 := if_pos (show i.val < m by dsimp [i]; omega)
    have b : inc m j = step 1 := if_pos h
    rwa [a,b,side_letters.1] at t
  have b : inc m j = east := by rw [inc,if_neg (show ¬j.val < m from h),if_pos rfl]
  rwa [b] at v

theorem north_stable (hn : 3 ≤ n) (m : ℕ) : Stable n m north := by
  let i : Fin n := ⟨1,by omega⟩
  let j : Fin n := ⟨2,by omega⟩
  have v := bit_stable m j
  by_cases h : 2 < m
  · have t := (bit_stable m i).plus v
    have a : inc m i = step 1 := if_pos (show i.val < m by dsimp [i]; omega)
    have b : inc m j = step 2 := if_pos h
    rwa [a,b,side_letters.2] at t
  have b : inc m j = north := by
    rw [inc,if_neg (show ¬j.val < m from h),if_neg (by dsimp [j]; decide : j.val ≠ 1)]
  rwa [b] at v

theorem uniform_lane (hn : 3 ≤ n) (m : ℕ) (c : Fin 4) :
    (uniform (Fin n)).E (fun x => (oneBit (walk m x) c : ℝ)) = 1/4 := by
  have a := east_stable hn m (fun x => (oneBit x c : ℝ))
  have b := north_stable hn m (fun x => (oneBit x c : ℝ))
  have d := north_stable hn m (fun x => (oneBit (x+east) c : ℝ))
  have e := (uniform (Fin n)).congr (fun x => frequency (walk m x) c)
  rw [(uniform _).add,(uniform _).add,(uniform _).add,(uniform _).const] at e
  linarith only [a,b,d,e]

def active (n m : ℕ) := univ.filter fun i : Fin n => i.val < m

theorem active_card (h : m ≤ n) : (active n m).card = m := by
  have e : (active n m).image Fin.val = range m := by
    ext k
    rw [mem_range,mem_image]
    constructor
    · rintro ⟨i,t,rfl⟩
      exact (mem_filter.mp t).2
    intro t
    exact ⟨⟨k,t.trans_le h⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,e,card_range]

end Dense

#print axioms Dense.east_stable
#print axioms Dense.north_stable
#print axioms Dense.uniform_lane
#print axioms Dense.active_card
end Bounds86
