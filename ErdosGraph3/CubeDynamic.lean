import ErdosGraph3.CubeStateFace
import ErdosGraph3.CubeOrdered

/-!
# Averaging on subcubes chosen by the word

One color at a time, the directions of a given color are required
to stay exactly the same when any of those bits are changed. This
makes resampling a whole color reversible. Other color classes need
not be preserved under the resampling.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {I : Finset V}

def Closed (J : Finset V → Finset V) := ∀ x y, J (paste (J x) y x) = J x

def swapBits (J : Finset V → Finset V) (p : Finset V × Finset V) := exchange (J p.1) p

variable {J : Finset V → Finset V}

theorem Closed.twice (h : Closed J) : Function.Involutive (swapBits J) := by
  rintro ⟨x,y⟩
  unfold swapBits
  rw [show J (exchange (J x) (x,y)).1 = J x from h x y]
  exact exchange_twice _ _

variable [Fintype V]

theorem Closed.average (h : Closed J) (f : Finset V → Finset V → ℝ) :
    (uniform V).E (fun x => (uniform V).E (fun y => f (J x) (paste (J x) y x))) =
      (uniform V).E (fun x => f (J x) x) := by
  let m := (Fintype.card (Finset V) : ℝ)⁻¹
  let e := Function.Involutive.toPerm _ h.twice
  have r := Equiv.sum_comp e (fun p => m * (m * f (J p.1) p.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at r
  have g : (uniform V).E (fun x => (uniform V).E (fun _ => f (J x) x)) =
      (uniform V).E (fun x => f (J x) x) := (uniform V).congr fun x => (uniform V).const _
  refine Eq.trans ?_ g
  simp only [Bounds934.Law.E,mul_sum]
  simp only [e,Function.Involutive.coe_toPerm,swapBits,exchange,h _ _] at r
  exact r

theorem Closed.score (h : Closed J) (f : Rules V) :
    (uniform V).E (fun x => ∑ i ∈ J x, bias (pin (J x) f x) i) =
      (uniform V).E (fun x => ∑ i ∈ J x, sign (f i x)) := by
  refine Eq.trans ?_ (h.average fun A z => ∑ i ∈ A, sign (f i z))
  exact (uniform V).congr fun x => (mean_sum (J x)
    (fun i y => sign (f i (paste (J x) y x)))).symm

variable {C : Type*} {c : Finset V → V → C}

def part (I : Finset V) (c : Finset V → V → C) (a : C) (x : Finset V) :=
  I.filter fun i => c x i = a

def Partition (I : Finset V) (c : Finset V → V → C) :=
  ∀ a, Closed (part I c a)

def seen (I : Finset V) (c : Finset V → V → C) (x : Finset V) := I.image (c x)

omit [LinearOrder V] [Fintype V] in
theorem part_sum (I : Finset V) (c : Finset V → V → C) (x : Finset V) (f : V → ℝ) :
    (∑ a ∈ seen I c x, ∑ i ∈ part I c a x, f i) = ∑ i ∈ I, f i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem _ hi) _

omit [LinearOrder V] [Fintype V] in
theorem part_card (I : Finset V) (c : Finset V → V → C) (x : Finset V) :
    (∑ a ∈ seen I c x, ((part I c a x).card : ℝ)) = I.card := by
  simpa using part_sum I c x (fun _ => 1)

omit [LinearOrder V] [Fintype V] in
theorem part_empty {a : C} {x : Finset V} (h : a ∉ seen I c x) : part I c a x = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have m := mem_filter.mp hi
  exact h (mem_image.mpr ⟨i,m⟩)

theorem Partition.transfer (h : Partition I c) (g : Finset V → Finset V → ℝ)
    (zero : ∀ x, g ∅ x = 0) :
    (uniform V).E (fun x => ∑ a ∈ seen I c x, (uniform V).E
      fun y => g (part I c a x) (paste (part I c a x) y x)) =
    (uniform V).E (fun x => ∑ a ∈ seen I c x, g (part I c a x) x) := by
  let A := univ.biUnion (seen I c)
  have u (x) : seen I c x ⊆ A := subset_biUnion_of_mem _ (mem_univ x)
  let t := fun a x => (uniform V).E fun y => g (part I c a x) (paste (part I c a x) y x)
  refine Eq.trans ((uniform V).congr (g := fun x => ∑ a ∈ A, t a x) ?_) ?_
  · intro x
    apply sum_subset (u x)
    intro a _ ha
    simp only [part_empty ha,zero,(uniform V).const]
  rw [mean_sum A t]
  have e : ∀ a ∈ A, (uniform V).E (t a) =
      (uniform V).E (fun x => g (part I c a x) x) := fun a _ => (h a).average g
  rw [sum_congr rfl e,← mean_sum A (fun a x => g (part I c a x) x)]
  apply (uniform V).congr
  intro x
  exact (sum_subset (u x) (fun a _ ha => by rw [part_empty ha,zero])).symm

theorem Partition.biases (h : Partition I c) (f : Rules V) :
    (uniform V).E (fun x =>
      ∑ a ∈ seen I c x, ∑ i ∈ part I c a x, bias (pin (part I c a x) f x) i) =
      ∑ i ∈ I, bias f i := by
  have r := h.transfer (fun A z => ∑ i ∈ A, sign (f i z)) (by simp)
  refine Eq.trans ?_ (r.trans ?_)
  · apply (uniform V).congr
    intro x
    exact sum_congr rfl (fun a _ => (mean_sum (part I c a x)
      (fun i y => sign (f i (paste (part I c a x) y x)))).symm)
  · simp_rw [part_sum]
    exact mean_sum I (fun i x => sign (f i x))

end Stream

#print axioms Stream.Closed.average
#print axioms Stream.Partition.biases
end Bounds86
