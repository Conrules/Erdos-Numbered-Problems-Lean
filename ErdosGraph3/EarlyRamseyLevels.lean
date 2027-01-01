import ErdosGraph3.EarlyRamseyCoverage

/-!
# Within an initial segment of the splits

The number s of levels is independent of the final exponent j.
The top target is 2^(j+s). The cuts stop at target 2^j.
We only need them on the prescribed numerical schedule.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable {σ : Law V} {L H R D δ : ℝ} {F : Family V L}
  {Γ' : Finset (SimpleGraph V)} {s t C : ℕ}

variable {P : Plan s L}

def Cuts (F : Family V L) (c : Finset V → Bool) (P : Plan s L) (j n q : ℕ) : Prop :=
  ∀ i < s, ∀ (σ : Law V) (Γ : Finset (SimpleGraph V)), #Γ ≤ q →
    ∃ μ : Law V, Dom (P.shift i) μ σ ∧
      ∀ E ∈ Γ, ∃ (A : SimpleGraph V) (G : Fin n → SimpleGraph V),
        Cut F c σ μ (P.shift i) (P.radius i) (P.added i) P.H (P.depth i) P.δ (j+i) E A G

def Precision (P : Plan s L) (j : ℕ) : Prop :=
  ∀ i < s, P.depth i + ((2:ℝ)^(j+i))^2 * L + log 2 ≤ P.H

theorem level (z : Cuts F c P j n q) (y : Precision P j)
    (v : i < s) (g : #Γ ≤ q) (e : Covered σ Γ (P.radius (i+1)) h)
    (o : ∀ E ∈ Γ, Rare F c σ (P.radius (i+1)) (P.depth (i+1)) (j+(i+1)) E) :
    ∃ (μ : Law V) (Γ' : Finset (SimpleGraph V)), #Γ' ≤ #Γ*n ∧
      Covered μ Γ' (P.radius i) (h - q*P.δ) ∧
      ∀ G ∈ Γ', Rare F c μ (P.radius i) (P.depth i) (j+i) G := by
  obtain ⟨μ,u,w⟩ := z i v σ Γ g
  choose A G x using (fun b : Γ => w b b.2)
  let Γ' := Γ.attach.biUnion (fun b => univ.image (G b))
  refine ⟨μ,Γ',?_,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _b ∈ Γ.attach, n := by
        apply sum_le_sum
        intro b _
        exact card_image_le.trans (by simp)
      _ = _ := by simp
  · refine refine_coverage e g P.nonneg u (P.law_step i v) A ?_
      (fun ν l b => (x b).active ν l)
    intro E t d f a
    rcases (x ⟨E,t⟩).cover d f a with l|⟨r,l⟩
    · exact .inr ⟨⟨E,t⟩,l⟩
    exact .inl ⟨_,mem_biUnion.mpr ⟨⟨E,t⟩,mem_attach _ _,mem_image_of_mem _ (mem_univ r)⟩,l⟩
  intro E t
  obtain ⟨b,_,a⟩ := mem_biUnion.mp t
  obtain ⟨r,_,rfl⟩ := mem_image.mp a
  exact (x b).small (o b b.2) u P.cap (zero_le_one.trans (P.laws i v.le))
    (P.law_step i v) (zero_le_one.trans (P.cost i v.le)) (P.pos i v)
    (P.weight_step i v) (y i v) r

theorem levels (z : Cuts F c P j n q) (y : Precision P j)
    (np : 1 ≤ n) (v : i ≤ s) (g : #Γ * n^i ≤ q) (e : Covered σ Γ (P.radius i) h)
    (o : ∀ E ∈ Γ, Rare F c σ (P.radius i) (P.depth i) (j+i) E) :
    ∃ (μ : Law V) (Γ' : Finset (SimpleGraph V)), #Γ' ≤ q ∧
      Covered μ Γ' (P.radius 0) (h - i*(q*P.δ)) ∧
      ∀ G ∈ Γ', Rare F c μ (P.radius 0) (P.depth 0) j G := by
  induction i generalizing Γ σ h with
  | zero => exact ⟨σ,Γ,by simpa using g,by simpa using e,o⟩
  | succ i ih =>
    have a : #Γ ≤ q := (Nat.le_mul_of_pos_right _ (one_le_pow₀ np)).trans g
    obtain ⟨μ,T,k,l,r⟩ := level z y v a e o
    have t : #T*n^i ≤ q := by
      apply (Nat.mul_le_mul_right _ k).trans
      rwa [mul_assoc,←pow_succ']
    rw [Nat.cast_succ,show h-((i:ℝ)+1)*(q*P.δ) = h-q*P.δ-i*(q*P.δ) by ring]
    exact ih (by omega) t l r

#print axioms level
#print axioms levels
end Bounds562.Early
