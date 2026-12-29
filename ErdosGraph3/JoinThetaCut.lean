import ErdosGraph3.JoinThetaPairs

/-!
# Separating two sets that may overlap

Choose one Boolean colour per vertex. Each ordered edge
survives in the prescribed orientation for exactly one of
the four independent choices at its ends. This loss of four
will be used only in an error term.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

def flipAt (x : V) (c : V → Bool) (v : V) := if v = x then !c v else c v

lemma flip_inv (x : V) : Function.Involutive (flipAt x) := by
  intro c
  funext v
  by_cases h : v = x <;> simp [flipAt,h]

def hit (p : V × V) (c : V → Bool) : ℕ :=
  if c p.1 = false ∧ c p.2 = true then 1 else 0

variable [Fintype V]

lemma flip_sum (x : V) (f : (V → Bool) → ℕ) :
    (∑ c, f (flipAt x c)) = ∑ c, f c :=
  Equiv.sum_comp (flip_inv x).toPerm f

lemma four_hits (p : V × V) (h : p.1 ≠ p.2) :
    4*(∑ c, hit p c) = Fintype.card (V → Bool) := by
  have e (c : V → Bool) :
      hit p c + hit p (flipAt p.1 c) + hit p (flipAt p.2 c) +
        hit p (flipAt p.1 (flipAt p.2 c)) = 1 := by
    cases a : c p.1 <;> cases b : c p.2 <;> simp [hit,flipAt,h,h.symm,a,b]
  have q := sum_congr (show (univ : Finset (V → Bool)) = univ from rfl) fun c _ => e c
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_univ] at q
  rw [flip_sum p.2 (fun c => hit p (flipAt p.1 c)),flip_sum,flip_sum] at q
  omega

theorem split_box (G : SimpleGraph V) (U W : Finset V) :
    ∃ A ⊆ U, ∃ B ⊆ W, Disjoint A B ∧ #(box G U W) ≤ 4*#(box G A B) := by
  let Z := box G U W
  let score (c : V → Bool) := ∑ p ∈ Z, hit p c
  obtain ⟨c,_,m⟩ := exists_max_image univ score univ_nonempty
  have h : ∑ w, 4*score w ≤ ∑ _ : V → Bool, 4*score c :=
    sum_le_sum fun w hw => Nat.mul_le_mul_left _ (m w hw)
  have a (p : V × V) (j : p ∈ Z) : 4*(∑ w, hit p w) = Fintype.card (V → Bool) :=
    four_hits p (mem_box.mp j).2.2.ne
  have d : #Z ≤ 4*score c := by
    change (∑ w, 4*(∑ p ∈ Z, hit p w)) ≤ _ at h
    rw [← Finset.mul_sum,sum_comm,Finset.mul_sum,sum_congr rfl a,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ,mul_comm] at h
    exact Nat.le_of_mul_le_mul_left h Fintype.card_pos
  let A := U.filter (fun u => c u = false)
  let B := W.filter (fun v => c v = true)
  refine ⟨A,filter_subset ..,B,filter_subset ..,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z u v
    exact Bool.false_ne_true ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  apply d.trans
  apply Nat.mul_le_mul_left
  simp only [score,hit,← sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro p hp
  obtain ⟨e,r,w⟩ := mem_filter.mp hp
  obtain ⟨u,v,g⟩ := mem_box.mp e
  exact mem_box.mpr ⟨mem_filter.mpr ⟨u,r⟩,mem_filter.mpr ⟨v,w⟩,g⟩

#print axioms four_hits
#print axioms split_box
end Bounds766.Join
