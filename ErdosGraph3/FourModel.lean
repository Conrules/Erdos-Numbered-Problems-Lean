import ErdosGraph3.FourCertificate
import ErdosGraph3.RainbowWalks

/-!
# From weighted tuples to ordinary balanced colourings

An off-diagonal edge has its prescribed colour with weight 11.
A loop has weight 1 in every colour. A repeated vertex precludes
a positive-weight rainbow labelling unless all four slots coincide.
This exceptional contribution costs at most n tuples in total.
-/

noncomputable section
namespace Bounds811.Four
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → C} {d : ℕ}

def paint (c : V → V → C) (x y : V) (i : C) : ℤ :=
  if x = y then 1 else if c x y = i then 11 else 0

def model (h : Balanced c d) : Weights V where
  w := paint c
  nonneg x y i := by unfold paint; split_ifs <;> decide
  symm x y i := by
    by_cases e : x = y
    · rw [e]
    · simp [paint,e,Ne.symm e,h.symm x y]
  unit x y := by
    by_cases e : x = y
    · simp [paint,e,C]
    · simp [paint,e]
  regular x i := by
    have e : ∀ y, paint c x y i =
        (if x = y then 1 else 0)+(if x ≠ y ∧ c x y = i then 11 else 0) := by
      intro y
      by_cases a : x = y <;> simp [paint,a]
    simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
    have num : #{z | x ≠ z ∧ c x z = i} = d := by
      refine Eq.trans ?_ (h.degree x i)
      apply congrArg Finset.card
      ext z
      simp
    rw [← sum_filter,sum_const,nsmul_eq_mul,num,h.order x]
    simp [C]
    ring

def Good (c : V → V → C) : Quad V → Prop
  | (x,y,z,t) => [x,y,z,t].Nodup ∧
    [c x y,c x z,c x t,c y z,c y t,c z t].Nodup

def flat : Quad V → Prop
  | (x,y,z,t) => x = y ∧ x = z ∧ x = t

def labelled (c : V → V → C) : Finset (Quad V) := univ.filter (Good c)

omit [Fintype V] in
theorem paint_spec {x y : V} {i : C} (h : paint c x y i ≠ 0) :
    x = y ∨ c x y = i := by
  unfold paint at h
  split_ifs at h <;> grind

private theorem classify (h : Balanced c d) (v : Quad V) (l : Label)
    (p : (model h).weight v l ≠ 0) (rain : read rainbow l ≠ 0) :
    flat v ∨ Good c v := by
  rcases v with ⟨x,y,z,w⟩
  rcases l with ⟨a,⟨b,d'⟩,⟨g,e⟩,f⟩
  change paint c x y a * paint c x z b * paint c x w g *
    paint c y z d' * paint c y w e * paint c z w f ≠ 0 at p
  simp only [ne_eq,mul_eq_zero,not_or] at p
  obtain ⟨⟨⟨⟨⟨pa,pb⟩,pc⟩,pd⟩,pe⟩,pf⟩ := p
  have ea := paint_spec pa
  have eb := paint_spec pb
  have ec := paint_spec pc
  have ed := paint_spec pd
  have ee := paint_spec pe
  have ef := paint_spec pf
  have nd : [a,b,g,d',e,f].Nodup := by
    by_contra bad
    simp [read,rainbow,bad] at rain
  have yx := h.symm y x
  have zx := h.symm z x
  have wx := h.symm w x
  have zy := h.symm z y
  have wy := h.symm w y
  have wz := h.symm w z
  by_cases inj : [x,y,z,w].Nodup
  · right
    refine ⟨inj,?_⟩
    simp at inj
    obtain ⟨⟨xy,xz,xw⟩,⟨yz,yw⟩,zw⟩ := inj
    rw [ea.resolve_left xy,eb.resolve_left xz,ec.resolve_left xw,
      ed.resolve_left yz,ee.resolve_left yw,ef.resolve_left zw]
    exact nd
  · left
    simp at inj nd
    unfold flat
    by_cases a1 : x = y
    · grind
    by_cases a2 : x = z
    · grind
    by_cases a3 : x = w
    · grind
    by_cases a4 : y = z
    · grind
    by_cases a5 : y = w
    · grind
    have a6 := inj a1 a2 a3 a4 a5
    grind

private theorem one_tuple (h : Balanced c d) (v : Quad V) :
    ∑ l, (model h).weight v l * read rainbow l ≤
      11^6*((if flat v then (1:ℤ) else 0)+(if Good c v then 1 else 0)) := by
  rw [← (model h).weight_sum v,sum_mul]
  refine sum_le_sum fun l _ => ?_
  by_cases p : (model h).weight v l = 0
  · simp [p]
  apply mul_le_mul_of_nonneg_left _ ((model h).weight_nonneg _ _)
  by_cases r : read rainbow l = 0
  · rw [r]
    split_ifs <;> decide
  have a := classify h v l p r
  have b : read rainbow l ≤ 1 := by
    rcases l with ⟨a,⟨b,k⟩,⟨g,e⟩,f⟩
    change (if [a,b,g,k,e,f].Nodup then (1:ℤ) else 0) ≤ 1
    split <;> decide
  apply b.trans
  rcases a with e | e
  · rw [if_pos e]; split <;> decide
  · rw [if_pos e]; split <;> decide

theorem flat_sum :
    ∑ v : Quad V, (if flat v then (1:ℤ) else 0) = Fintype.card V := by
  have e : ∀ x y z t : V, (if flat (x,y,z,t) then (1:ℤ) else 0) =
      if x = t then (if x = z then (if x = y then 1 else 0) else 0) else 0 := by
    intro x y z t
    unfold flat
    split_ifs <;> grind
  simp only [Fintype.sum_prod_type,e,sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,nsmul_eq_mul,mul_one]

theorem model_upper (h : Balanced c d) :
    (model h).total rainbow ≤ 11^6*((Fintype.card V:ℤ)+#(labelled c)) := by
  rw [Weights.as_tuples]
  apply (sum_le_sum (s := univ) (fun v _ => one_tuple h v)).trans
  rw [← mul_sum,sum_add_distrib,flat_sum,sum_boole]
  exact le_rfl

theorem eleven_count (h : Balanced c d) :
    180*(Fintype.card V)^4 ≤ 61831*(Fintype.card V + #(labelled c)) := by
  have low := (model h).rainbow_weight
  have high := model_upper h
  have b : 180*(Fintype.card V:ℤ)^4 ≤ 61831*((Fintype.card V:ℤ)+#(labelled c)) := by
    linarith only [low,high]
  exact_mod_cast b

#print axioms eleven_count
end Bounds811.Four
