import ErdosGraph3.SplitTrialSearch

/-!
# Only testing diffuse inputs with dense pair coverage

At a live level, all atom masses are at most exp(-radius)/4
and each admissible change of law sees at least half of the
pairs. All parent classes already satisfy the rarity bound.
One successful split at this specific law and class list
suffices to reach a live level one step lower.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {X : Type} [Fintype X] {σ μ : Law X}
  {Γ : Finset (SimpleGraph X)} {f : Finset X → Bool}
  {i s j n C N t q : ℕ} {M r h a b : ℝ}
  {P : Plan s M} {F : Family X M}

def request (F : Family X M) (f : Finset X → Bool) (P : Plan s M)
    (j n i : ℕ) (σ : Law X) (Γ : Finset (SimpleGraph X)) : Request X where
  M := M
  family := F
  colour := f
  input := σ
  classes := Γ
  n := n
  k := j+i
  U := P.shift i
  r := P.radius i
  b := P.added i
  h := P.H
  d := P.depth i
  δ := P.δ

def Thin (μ : Law X) (r : ℝ) := ∀ x, μ x ≤ exp (-r)/4

lemma Thin.move (w : Thin σ h) (u : Dom a μ σ) (l : r+a ≤ h) : Thin μ r := by
  intro x
  apply (u x).trans
  apply (mul_le_mul_of_nonneg_left (w x) (exp_pos a).le).trans
  rw [←mul_div_assoc,←exp_add]
  exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [l])) (by norm_num)

structure Live (F : Family X M) (f : Finset X → Bool) (P : Plan s M)
    (j n q i : ℕ) (σ : Law X) (Γ : Finset (SimpleGraph X)) : Prop where
  count : #Γ * n^i ≤ q
  thin : Thin σ (P.radius i)
  cover : Covered σ Γ (P.radius i) (1/2+i*(q*P.δ))
  rare : ∀ E ∈ Γ, Rare F f σ (P.radius i) (P.depth i) (j+i) E

theorem descend (z : Live F f P j n q (i+1) σ Γ)
    (np : 1 ≤ n) (v : i < s) (y : Precision P j)
    (t : Result (request F f P j n i σ Γ)) :
    ∃ μ Γ', Live F f P j n q i μ Γ' := by
  obtain ⟨μ,u,w⟩ := t
  simp only [request] at u w
  choose A G x using (fun b : Γ => w b b.2)
  let Γ' := Γ.attach.biUnion (fun b => univ.image (G b))
  have p : #Γ' ≤ #Γ*n := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _b ∈ Γ.attach, n := by
        apply sum_le_sum
        intro b _
        exact card_image_le.trans (by simp)
      _ = _ := by simp
  refine ⟨μ,Γ',?_,z.thin.move u (P.law_step i v),?_,?_⟩
  · apply (Nat.mul_le_mul_right _ p).trans
    rw [mul_assoc,←pow_succ']
    exact z.count
  · have g := (Nat.le_mul_of_pos_right _ (one_le_pow₀ (n := i+1) np)).trans z.count
    rw [show (1:ℝ)/2+i*(q*P.δ) = 1/2+↑(i+1:ℕ)*(q*P.δ)-q*P.δ by push_cast; ring]
    refine refine_coverage z.cover g P.nonneg u (P.law_step i v) A ?_
      (fun ν l b => (x b).active ν l)
    intro E t d f a
    rcases (x ⟨E,t⟩).cover d f a with l|⟨r,l⟩
    · exact .inr ⟨⟨E,t⟩,l⟩
    exact .inl ⟨_,mem_biUnion.mpr ⟨⟨E,t⟩,mem_attach _ _,mem_image_of_mem _ (mem_univ r)⟩,l⟩
  intro E t
  obtain ⟨b,_,a⟩ := mem_biUnion.mp t
  obtain ⟨r,_,rfl⟩ := mem_image.mp a
  exact (x b).small (z.rare b b.2) u P.cap (zero_le_one.trans (P.laws i v.le))
    (P.law_step i v) (zero_le_one.trans (P.cost i v.le)) (P.pos i v)
    (P.weight_step i v) (y i v) r


#print axioms Thin.move
#print axioms descend
end Bounds562.Trial
