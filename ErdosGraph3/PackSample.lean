import ErdosGraph3.PackHost

/-!
# Choose a law on unused points

From a balanced row of weights we discard all previously occupied sites.
Normalizing the surviving mass gives both the pointwise bound and the
bound on the chance of hitting any red neighbourhood.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ}

def Law.hit (P : Law B) (G : SimpleGraph V) (u : V) := mass (near G B u) P.p

structure Law.Light (P : Law B) (G : SimpleGraph V) (n D M : ℝ) : Prop where
  point : ∀ z ∈ B, P.p z ≤ 2*M/n
  hit : ∀ u ∈ B, P.hit G u ≤ 4*D/n

lemma remaining (m : 0 ≤ M) (bw : Bounded B w M)
    (s : 3*n/4 ≤ mass B w) (A : Finset V) (card : 4*(#A:ℝ)*M ≤ n) :
    n/2 ≤ mass (B \ A) w := by
  have sub : B ∩ A ⊆ B := inter_subset_left
  have cap := mass_bound sub bw
  have sz := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show B ∩ A ⊆ A from inter_subset_right))) m
  have e : mass (B \ A) w + mass (B ∩ A) w = mass B w := by
    unfold mass
    rw [← sum_union (by
      exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_inter.mp g).2),
      sdiff_union_inter]
  linarith

theorem sample_mass (host : Host G B n D J) (bw : Bounded B w M)
    (bal : Balanced G B n D w) (A : Finset V) (kept : n/2 ≤ mass (B \ A) w) :
    ∃ P : Law B, P.Light G n D M ∧
      (∀ z ∈ B, 0 < P.p z → z ∉ A ∧ 0 < w z) ∧ ∀ z ∈ B, P.p z * n ≤ 2 * w z := by
  let R := mass (B \ A) w
  change n/2 ≤ R at kept
  have p := host.pos
  have rp : 0 < R := by linarith
  let f (z : V) := if z ∉ A then w z / R else 0
  have pos (z : V) (hz : z ∈ B) : 0 ≤ f z := by
    unfold f
    split
    · exact div_nonneg (bw _ hz).1 rp.le
    · exact le_rfl
  have total : ∑ z ∈ B, f z = 1 := by
    unfold f
    have e : B.filter (fun z => z ∉ A) = B \ A := by ext; simp
    rw [← sum_filter,e]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ rp.ne'
  let P : Law B := ⟨f,pos,total⟩
  have part (z : V) (hz : z ∈ B) : P.p z * R ≤ w z := by
    change f z * R ≤ w z
    unfold f
    split
    · rw [div_mul_cancel₀ _ rp.ne']
    · rw [zero_mul]
      exact (bw z hz).1
  refine ⟨P,⟨?_,?_⟩,?_,?_⟩
  · intro z hz
    rw [le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left kept (P.nonneg z hz),part z hz,(bw z hz).2]
  · intro u hu
    have s : P.hit G u * R ≤ mass (near G B u) w := by
      unfold Law.hit mass
      rw [Finset.sum_mul]
      exact sum_le_sum (fun z hz => part z (near_subset hz))
    have r : 0 ≤ P.hit G u := sum_nonneg (fun z hz => P.nonneg z (near_subset hz))
    rw [le_div_iff₀ p]
    linarith only [s,mul_le_mul_of_nonneg_left kept r,bal.2 _ hu]
  · intro z hz nz
    refine ⟨?_,(mul_pos nz rp).trans_le (part _ hz)⟩
    intro inA
    change 0 < f z at nz
    simp [f,inA] at nz
  · intro z hz
    linarith only [mul_le_mul_of_nonneg_left kept (P.nonneg z hz),part z hz]

theorem sample (host : Host G B n D J) (q : Room n D J M a d t) (bw : Bounded B w M)
    (bal : Balanced G B n D w) (A : Finset V) (sz : #A ≤ t) :
    ∃ P : Law B, P.Light G n D M ∧ ∀ z ∈ B, 0 < P.p z → z ∉ A ∧ 0 < w z := by
  have cap : 4*(#A:ℝ)*M ≤ n := by
    refine le_trans ?_ q.used
    have z : (#A:ℝ) ≤ t := by exact_mod_cast sz
    exact mul_le_mul_of_nonneg_right (by linarith) q.mp.le
  obtain ⟨P,l,u,_⟩ := sample_mass host bw bal A (remaining q.mp.le bw bal.1 A cap)
  exact ⟨P,l,u⟩

#print axioms remaining
#print axioms sample_mass
#print axioms sample
end Bounds567.Packing
