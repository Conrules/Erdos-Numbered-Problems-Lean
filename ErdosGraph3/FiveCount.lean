import ErdosGraph3.FiveAverage
import ErdosGraph3.RainbowWalks

/-!
# From regular weights to actual rainbow K4's

Each real edge has weight m in its prescribed colour. A loop has
weight 1 in every colour. A repeated vertex in the first four slots
forces two equal colours unless all four vertices coincide. The
exceptional contribution is bounded by n ordered quadruples.
-/

noncomputable section
namespace Bounds811.Five
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {m d : ℕ} {c : V → V → C m}

def paint (c : V → V → C m) (x y : V) (i : C m) : ℤ :=
  if x = y then 1 else if c x y = i then m else 0

def model (h : Balanced c d) : Weights m V where
  w := paint c
  nonneg x y i := by unfold paint; split_ifs <;> positivity
  symm x y i := by
    by_cases e : x = y
    · rw [e]
    · simp [paint,e,Ne.symm e,h.symm x y]
  unit x y := by
    by_cases e : x = y <;> simp [paint,e,C]
  regular x i := by
    have e : ∀ y, paint c x y i =
        (if x = y then 1 else 0)+(if x ≠ y ∧ c x y = i then (m:ℤ) else 0) := by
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

abbrev Quad (V : Type*) := V × V × V × V

def front : Slots V → Quad V
  | (x,y,z,u,_) => (x,y,z,u)

def flat : Quad V → Prop
  | (x,y,z,u) => x = y ∧ x = z ∧ x = u

def Good (c : V → V → C m) : Quad V → Prop
  | (x,y,z,u) => [x,y,z,u].Nodup ∧
    [c x y,c x z,c y z,c x u,c y u,c z u].Nodup

def labelled (c : V → V → C m) : Finset (Quad V) := univ.filter (Good c)

omit [Fintype V] in
theorem paint_spec {x y : V} {i : C m} (h : paint c x y i ≠ 0) :
    x = y ∨ c x y = i := by
  unfold paint at h
  split_ifs at h <;> grind

private theorem classify (h : Balanced c d) (v : Slots V) (l : Labels m)
    (p : (model h).weight v l ≠ 0) (r : indicator l ≠ 0) :
    flat (front v) ∨ Good c (front v) := by
  rcases v with ⟨x,y,z,u,v⟩
  rcases l with ⟨⟨a,b,k⟩,⟨e,f,g⟩,q,j⟩
  change paint c x y a * paint c x z b * paint c y z k *
    (paint c x u e * paint c y u f * paint c z u g) *
    (model h).column x y z v q * paint c u v j ≠ 0 at p
  simp only [ne_eq,mul_eq_zero,not_or] at p
  obtain ⟨⟨⟨⟨⟨pa,pb⟩,pk⟩,⟨⟨pe,pf⟩,pg⟩⟩,_⟩,_⟩ := p
  have ea := paint_spec pa
  have eb := paint_spec pb
  have ek := paint_spec pk
  have ee := paint_spec pe
  have ef := paint_spec pf
  have eg := paint_spec pg
  have nd : [a,b,k,e,f,g].Nodup := by
    by_contra bad
    simp [indicator,rain,bad] at r
  have yx := h.symm y x
  have zx := h.symm z x
  have ux := h.symm u x
  have zy := h.symm z y
  have uy := h.symm u y
  have uz := h.symm u z
  by_cases inj : [x,y,z,u].Nodup
  · right
    refine ⟨inj,?_⟩
    simp at inj
    obtain ⟨⟨xy,xz,xu⟩,⟨yz,yu⟩,zu⟩ := inj
    rw [ea.resolve_left xy,eb.resolve_left xz,ek.resolve_left yz,
      ee.resolve_left xu,ef.resolve_left yu,eg.resolve_left zu]
    exact nd
  · left
    simp at inj nd
    dsimp [flat,front]
    by_cases a1 : x = y
    · grind
    by_cases a2 : x = z
    · grind
    by_cases a3 : x = u
    · grind
    by_cases a4 : y = z
    · grind
    by_cases a5 : y = u
    · grind
    have a6 := inj a1 a2 a3 a4 a5
    grind

private theorem one_tuple (h : Balanced c d) (v : Slots V) :
    ∑ l, (model h).weight v l * indicator l ≤
      (m:ℤ)^10*((if flat (front v) then (1:ℤ) else 0) +
        (if Good c (front v) then 1 else 0)) := by
  rw [← (model h).weight_sum v,sum_mul]
  refine sum_le_sum fun l _ => ?_
  by_cases p : (model h).weight v l = 0
  · simp [p]
  apply mul_le_mul_of_nonneg_left _ ((model h).weight_nonneg _ _)
  by_cases r : indicator l = 0
  · rw [r]
    split_ifs <;> decide
  have a := classify h v l p r
  have b : indicator l ≤ 1 := by
    rcases l with ⟨⟨a,b,k⟩,⟨e,f,g⟩,q,j⟩
    change (if [a,b,k,e,f,g].Nodup then (1:ℤ) else 0) ≤ 1
    split <;> decide
  apply b.trans
  rcases a with e | e
  · rw [if_pos e]; split <;> decide
  · rw [if_pos e]; split <;> decide

theorem front_sum (F : Quad V → ℤ) :
    ∑ v : Slots V, F (front v) = (Fintype.card V:ℤ) * ∑ v, F v := by
  simp only [Fintype.sum_prod_type,front,sum_const,card_univ,nsmul_eq_mul,mul_sum]

theorem flat_sum :
    ∑ v : Quad V, (if flat v then (1:ℤ) else 0) = Fintype.card V := by
  have e : ∀ x y z u : V, (if flat (x,y,z,u) then (1:ℤ) else 0) =
      if x = u then (if x = z then (if x = y then 1 else 0) else 0) else 0 := by
    intro x y z u
    unfold flat
    split_ifs <;> grind
  simp only [Fintype.sum_prod_type,e,sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,nsmul_eq_mul,mul_one]

theorem model_upper (h : Balanced c d) :
    (model h).total indicator ≤
    (m:ℤ)^10*((Fintype.card V:ℤ)*((Fintype.card V:ℤ)+#(labelled c))) := by
  apply (sum_le_sum (s := univ) (fun v _ => one_tuple h v)).trans
  rw [← mul_sum,front_sum (fun w => (if flat w then (1:ℤ) else 0) +
      (if Good c w then 1 else 0)),sum_add_distrib,flat_sum,sum_boole]
  exact le_rfl

theorem count [Nonempty V] {D : Atlas m} {den : ℕ} (ok : D.Valid den)
    (hm : 0 < m) (h : Balanced c d) :
    Fintype.card V ^ 4 ≤ den * (Fintype.card V + #(labelled c)) := by
  have low := (model h).weighted_rainbow ok (by positivity)
  have high := model_upper h
  have all := low.trans (mul_le_mul_of_nonneg_left high (by positivity))
  have b : (Fintype.card V:ℤ)^4 ≤ (den:ℤ) * ((Fintype.card V:ℤ)+#(labelled c)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℤ)^10*(Fintype.card V:ℤ) by positivity)
    convert all using 1 <;> ring
  exact_mod_cast b

#print axioms count
end Bounds811.Five
