import ErdosGraph3.CliqueEarSpare

/-!
# Two large pools force an ear in the other colour

Pick neighbours for all other roots. From the two
remaining pools take two vertices apiece. The four
crossings between these two pairs extend the opposite
clique by two vertices and complete its ear.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


theorem Dry.fork (h : Dry C S X false) (o : Blocked Cᶜ S #X false)
    (p : ∀ v ∈ X, #X-1 ≤ #(pool C S X v)) (a : v₁ ∈ X) (b : v₂ ∈ X)
    (d : v₁ ≠ v₂) (u : #X ≤ #(pool C S X v₁))
    (v : #X+2 ≤ #(pool C S X v₂)) : False := by
  let Y := (X.erase v₁).erase v₂
  have t : Y ⊆ X := (erase_subset _ _).trans (erase_subset _ _)
  have s : #Y+2 = #X := by
    have := card_erase_add_one (mem_erase.mpr ⟨d.symm,b⟩)
    have := card_erase_add_one a
    unfold Y; omega
  have a' : v₁ ∉ Y := by simp [Y]
  have b' : v₂ ∉ Y := by simp [Y]
  obtain ⟨T,l,c,w⟩ := h.pick t fun z j => (by omega : #Y ≤ #X-1).trans (p z (t j))
  obtain ⟨x,i,g,y,j,k,e⟩ := spare (by omega : #T+2 ≤ #(pool C S X v₁))
  let U := insert x (insert y T)
  have z : #U+2 ≤ #(pool C S X v₂) := by
    have := card_insert_le x (insert y T)
    have := card_insert_le y T
    unfold U; omega
  obtain ⟨r,f,m,q,n',w',r'⟩ := spare z
  have l₁ : r ≠ x ∧ r ≠ y ∧ r ∉ T := by simpa [U] using m
  have l₂ : q ≠ x ∧ q ≠ y ∧ q ∉ T := by simpa [U] using w'
  have c' := extend c (l.more h t a a' i g)
  have c'' : Cᶜ.IsClique (↑(insert r (insert x T)) : Set W) := by
    apply extend c'
    intro z z'
    rcases mem_insert.mp z' with rfl|z'
    · exact h.cross b a d.symm f i l₁.1
    exact l.more h t b b' f l₁.2.2 z z'
  have h' := o _ (insert_subset (sub_pool _ _ _ _ f)
    (insert_subset (sub_pool _ _ _ _ i) l.sub)) c'' (by
      rw [card_insert_of_notMem (by simp [l₁.1,l₁.2.2]),card_insert_of_notMem g]
      omega)
  have o₁ : y ∈ S \ insert r (insert x T) := mem_sdiff.mpr
    ⟨sub_pool _ _ _ _ j,by simp [l₁.2.1.symm,e.symm,k]⟩
  have o₂ : q ∈ S \ insert r (insert x T) := mem_sdiff.mpr
    ⟨sub_pool _ _ _ _ n',by simp [r'.symm,l₂.1,l₂.2.2]⟩
  exact h' r (mem_insert_self _ _) x (mem_insert_of_mem (mem_insert_self _ _))
    (iff_of_false l₁.1 (by decide)) y o₁ q o₂ (h.cross b a d.symm f j l₁.2.1)
    (h.cross a b d i n' l₂.1.symm) (h.cross a b d j n' l₂.2.1.symm)

#print axioms Dry.fork
end Bounds545.Ear
