import ErdosGraph3.SkewBalanceIncidence

/-!
# A finite upper bound for the threshold in Erdős 563

Apply the local counting lemma to the edge sets of all m-cliques.
A fixed pair of vertices is in at most choose(n−2,m−2) such cliques.
-/

noncomputable section
namespace Bounds563.Balance
open Finset SimpleGraph Real Bounds563.Entropy RamseyGaps.Local
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {B S X Y E : Finset V} {T : Finset (Finset V)}
  {x y : V} {m n k b d : ℕ} {α p q c : ℝ}

lemma tests (T : Finset (Finset V)) (S : Finset V)
    (h : α * #(S.powersetCard 2) < (#(T ∩ S.powersetCard 2):ℝ) ∧
      α * #(S.powersetCard 2) < (#(S.powersetCard 2 \ T):ℝ)) :
    α * (#S:ℝ) * (#S-1) < mass (red T) S ∧
      α * (#S:ℝ) * (#S-1) < mass (red T)ᶜ S := by
  obtain ⟨a,b⟩ := h
  have g : (#(S.powersetCard 2 \ T):ℝ) + #(S.powersetCard 2 ∩ T) = #(S.powersetCard 2) := by
    exact_mod_cast card_sdiff_add_card_inter (S.powersetCard 2) T
  rw [inter_comm] at g
  rw [card_powersetCard,Nat.cast_choose_two] at a b g
  have r := mass_compl (red T) S
  have q := red_mass T S
  constructor <;> linarith only [a,b,g,r,q]

lemma derive (P : Finset V) (T : Finset (Finset V)) (i : #S = m) (l : S ⊆ P)
    (h : ∀ B ∈ cliques P m, B ⊆ P.powersetCard 2 →
      α * #B < (#(T ∩ B):ℝ) ∧ α * #B < (#(B \ T):ℝ)) :
    α * (#S:ℝ) * (#S-1) < mass (red T) S ∧
      α * (#S:ℝ) * (#S-1) < mass (red T)ᶜ S := by
  apply tests
  apply h
  · exact mem_image.mpr ⟨S,mem_powersetCard.mpr ⟨l,i⟩,rfl⟩
  intro E v
  obtain ⟨j,r⟩ := mem_powersetCard.mp v
  exact mem_powersetCard.mpr ⟨j.trans l,r⟩

theorem finite_upper (a : 0 ≤ α) (q : α ≤ 1/2) (k : 3 ≤ m)
    (h : 2*exp 1 * (m.choose 2:ℝ) * ((n-2).choose (m-2):ℝ) ≤ exp (m.choose 2 * rate α)) :
    F n α ≤ m := by
  have u : 3 ≤ m.choose 2 := by
    exact (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 k)
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m.choose 2 ≠ 0)
  rw [e,Nat.cast_succ] at h
  let P : Finset (Fin n) := univ
  have j := system_of_cliques P e
  have c : #P = n := by simp [P]
  rw [c] at j
  obtain ⟨T,_,w⟩ := Tail.local_balance a q (by omega : 0 < b) j h (P.powersetCard 2)
  apply Nat.sInf_le (s := {l | ∃ G : SimpleGraph (Fin n), balanced G l α})
  refine ⟨red T,(exact_size (by omega : 2 ≤ m)).mpr ?_⟩
  intro S i
  have z : (fun a b : Finset (Fin n) => Classical.propDecidable (a = b)) =
      (@Finset.decidableEq (Fin n) (fun a b => Classical.propDecidable (a = b))) := Subsingleton.elim _ _
  rw [z] at w
  exact derive P T i (subset_univ _) w
#print axioms tests
#print axioms finite_upper
end Bounds563.Balance
