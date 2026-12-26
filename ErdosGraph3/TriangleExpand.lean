import ErdosGraph3.TriangleBounds

/-!
# Adding vertices on two sides of a triangle-free graph

Assume P and Q are disjoint independent sets. Add a vertices
joined to Q and b vertices joined to P, with a complete bipartite
graph on the two new sets. In particular we do not add any missing
edges between P and Q.
-/

namespace Bounds1011.Expand
open Sum SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V) (P Q : V → Prop) (a b : ℕ)

abbrev Nodes (V : Type) (a b : ℕ) := V ⊕ Fin a ⊕ Fin b

def link : Nodes V a b → Nodes V a b → Prop
  | inl i, inl j => G.Adj i j
  | inl i, inr (inl _) => Q i
  | inl i, inr (inr _) => P i
  | inr (inl _), inl i => Q i
  | inr (inr _), inl i => P i
  | inr (inl _), inr (inr _) => True
  | inr (inr _), inr (inl _) => True
  | _, _ => False

def graph : SimpleGraph (Nodes V a b) where
  Adj := link G P Q a b
  symm := ⟨by
    rintro (i|i|i) (j|j|j) <;> simp [link]
    exact fun h => h.symm⟩
  loopless := ⟨by rintro (i|i|i) <;> simp [link]⟩

theorem free (ht : Tri G) (hp : ∀ i j, P i → P j → G.Adj i j → False)
    (hq : ∀ i j, Q i → Q j → G.Adj i j → False) (hd : ∀ i, P i → Q i → False) :
    Tri (graph G P Q a b) := by
  rintro (i|i|i) (j|j|j) (k|k|k) <;>
    simp [graph, link] <;> unfold Tri at ht <;> grind

theorem needs {k : ℕ} (hc : Needs G k) : Needs (graph G P Q a b) k := by
  intro c h
  exact hc (c ∘ inl) (fun i j e => h (x := inl i) (y := inl j) e)

variable [DecidableRel G.Adj] [DecidablePred P] [DecidablePred Q]
instance : DecidableRel (graph G P Q a b).Adj := by
  rintro (i|i|i) (j|j|j) <;> simp only [graph,link] <;> infer_instance

variable [Fintype V]

theorem count :
    darts (graph G P Q a b) = darts G + 2*(a * size Q + b * size P + a*b) := by
  have calcSize (p : V → Prop) [DecidablePred p] (k : ℕ) :
      (∑ x : V, (if p x then univ else (∅ : Finset (Fin k))).card) =
        k * (univ.filter p).card := by
    rw [← Nat.cast_id (univ.filter p).card, ← sum_boole, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : p i <;> simp [h]
  simp [darts, Fintype.sum_sum_type, graph, link, sum_add_distrib, size, calcSize]
  ring

theorem lower {k m n e p q : ℕ}
    (ht : Tri G) (hc : Needs G k) (hp : ∀ i j, P i → P j → G.Adj i j → False)
    (hq : ∀ i j, Q i → Q j → G.Adj i j → False) (hd : ∀ i, P i → Q i → False)
    (hn : Fintype.card V + a + b = n)
    (he : darts G = 2*e) (hP : size P = p) (hQ : size Q = q)
    (hm : m ∈ thresholds (k+1) n) : e + a*q + b*p + a*b < m := by
  have hcard : Fintype.card (Nodes V a b) = n := by simpa [Nodes,add_assoc] using hn
  have h := threshold_lb _ hcard (free G P Q a b ht hp hq hd) (needs G P Q a b hc) hm
  rw [count,he,hP,hQ] at h
  omega

#print axioms lower
end Bounds1011.Expand
