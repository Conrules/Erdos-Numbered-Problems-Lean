import ErdosGraph3.TriangleBounds

/-!
# Mycielski's construction, with counts and a specified independent set

We keep track of the independent shadows and also the apex
together with any independent set among the old vertices.
-/

namespace Bounds1011.Myc
open Sum SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V)

abbrev Nodes (V : Type) := V ⊕ V ⊕ Unit
abbrev orig (v : V) : Nodes V := inl v
abbrev shadow (v : V) : Nodes V := inr (inl v)
abbrev apex : Nodes V := inr (inr ())

def link : Nodes V → Nodes V → Prop
  | inl i, inl j => G.Adj i j
  | inl i, inr (inl j) => G.Adj i j
  | inr (inl i), inl j => G.Adj i j
  | inr (inl _), inr (inr _) => True
  | inr (inr _), inr (inl _) => True
  | _, _ => False

def graph : SimpleGraph (Nodes V) where
  Adj := link G
  symm := ⟨by
    rintro (i|i|i) (j|j|j) <;> simp [link] <;> exact fun h => h.symm⟩
  loopless := ⟨by rintro (i|i|i) <;> simp [link]⟩

theorem free (ht : Tri G) : Tri (graph G) := by
  rintro (i|i|i) (j|j|j) (k|k|k) <;> simp [graph, link] <;> exact ht _ _ _

/-- Recolour the old vertices that share the apex colour. -/
theorem needs {k : ℕ} (hc : Needs G k) : Needs (graph G) (k+1) := by
  intro c hh
  let e := Equiv.swap (c apex) (Fin.last k)
  let f := e ∘ c
  have h : Proper (graph G) f := fun _ _ he eq => hh he (e.injective eq)
  have ha : f apex = Fin.last k := by simp [f,e]
  let d := fun i => if f (orig i) = f apex then f (shadow i) else f (orig i)
  have hd (i : V) : d i ≠ f apex := by
    dsimp [d]
    split
    · exact h (x := shadow i) (y := apex) trivial
    · assumption
  have hu (i : V) : (d i).val < k := by
    have hn := hd i
    rw [ha] at hn
    have he : (d i).val ≠ k := fun eq => hn (Fin.ext eq)
    omega
  apply hc (fun i => ⟨(d i).val, hu i⟩)
  intro i j hij he
  have he' : d i = d j := Fin.ext (congrArg (@Fin.val k) he)
  have hoo := h (x := orig i) (y := orig j) hij
  have hos := h (x := orig i) (y := shadow j) hij
  have hso := h (x := shadow i) (y := orig j) hij
  unfold d at he'
  split_ifs at he' <;> grind

def side (P : V → Prop) : Nodes V → Prop
  | inl i => P i
  | inr (inl _) => False
  | inr (inr _) => True

def copies : Nodes V → Prop
  | inr (inl _) => True
  | _ => False

variable (P : V → Prop)

theorem left (hp : ∀ i j, P i → P j → G.Adj i j → False) :
    ∀ i j, side P i → side P j → (graph G).Adj i j → False := by
  rintro (i|i|i) (j|j|j) <;> simp [graph, link, side]
  grind

theorem right : ∀ i j, copies i → copies j → (graph G).Adj i j → False := by
  rintro (i|i|i) (j|j|j) <;> simp [graph, link, copies]

theorem disj : ∀ i, side P i → copies i → False := by
  rintro (i|i|i) <;> simp [side, copies]

instance [DecidableRel G.Adj] : DecidableRel (graph G).Adj := by
  rintro (i|i|i) (j|j|j) <;> simp only [graph,link] <;> infer_instance

instance [DecidablePred P] : DecidablePred (side P) := by
  rintro (i|i|i) <;> simp only [side] <;> infer_instance

instance : DecidablePred (copies (V := V)) := by
  rintro (i|i|i) <;> simp only [copies] <;> infer_instance

variable [Fintype V]

theorem order : Fintype.card (Nodes V) = 2 * Fintype.card V + 1 := by
  simp [Nodes,two_mul,add_assoc]

theorem count [DecidableRel G.Adj] :
    darts (graph G) = 3 * darts G + 2 * Fintype.card V := by
  simp [darts, Fintype.sum_sum_type, graph, link, sum_add_distrib]
  ring

theorem size_left [DecidablePred P] : size (side P) = size P + 1 := by
  simp [size,side,Fintype.sum_sum_type]

theorem size_right : size (copies (V := V)) = Fintype.card V := by
  simp [size,copies,Fintype.sum_sum_type]

#print axioms needs
#print axioms count
end Bounds1011.Myc
