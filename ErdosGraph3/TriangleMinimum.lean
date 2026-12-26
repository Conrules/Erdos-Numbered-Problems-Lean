import ErdosGraph3.TriangleDense

/-!
# A finite upper bound in Erdős problem 1013

This uses the minimum-order convention in
https://www.erdosproblems.com/1013 and
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1013.lean

We give a kernel proof of the known h₃(6) ≤ 40 bound of
Goedgebeur using a 215-edge graph, and iterate Mycielski.
https://arxiv.org/abs/1707.07581
The asymptotic and the consecutive-ratio question remain open.
-/

namespace Bounds1013
open Bounds1011 SimpleGraph

noncomputable def h3 (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

def Realized (k n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    Fintype.card V = n ∧ Tri G ∧ Needs G k ∧ ∃ f : V → Fin (k+1), Proper G f

variable {k n : ℕ}

theorem Realized.bound (h : Realized k n) : h3 (k+1) ≤ n := by
  obtain ⟨V,ft,G,hn,ht,hc,c,hp⟩ := h
  let e := (Fintype.equivFinOfCardEq hn).symm
  let H := G.comap e
  let i : H ≃g G := ⟨e,Iff.rfl⟩
  have cl : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,d,hab,had,hbd,_⟩ := is3Clique_iff.mp hs
    exact ht (e a) (e b) (e d) hab had hbd
  have hle := hc.chromatic.trans (chromaticNumber_mono_of_hom i.symm.toHom)
  have hup : H.Colorable (k+1) := by
    exact ⟨⟨c ∘ e,fun {u v} he => hp (x := e u) (y := e v) he⟩⟩
  exact Nat.sInf_le ⟨H,cl,le_antisymm hup.chromaticNumber_le hle⟩

theorem Realized.lift (h : Realized k n) : Realized (k+1) (2*n+1) := by
  obtain ⟨V,ft,G,hn,ht,hc,c,hp⟩ := h
  let f : Myc.Nodes V → Fin (k+1+1) :=
    Sum.elim (fun i => (c i).succ)
      (Sum.elim (fun i => (c i).succ) (fun _ => 0))
  refine ⟨Myc.Nodes V, inferInstance, Myc.graph G, by rw [Myc.order,hn],
    Myc.free G ht, Myc.needs G hc, f, ?_⟩
  rintro (i|i|i) (j|j|j) <;> simp [f, Myc.graph, Myc.link] <;>
    first | exact fun e => hp e | exact (Fin.succ_ne_zero _).symm

theorem Realized.iterate (h : Realized k n) (t : ℕ) :
    Realized (k+t) ((n+1)*2^t-1) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ,← mul_assoc]
    have hp : 0 < (n+1)*2^t := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
    rw [show (n+1)*2^t*2-1 = 2*((n+1)*2^t-1)+1 by omega]
    exact ih.lift

theorem realized40 : Realized 5 40 :=
  ⟨Bounds1011.Dense.V, inferInstance, Bounds1011.Dense.G, Fintype.card_fin _,
    Bounds1011.Dense.free, Bounds1011.Dense.six, Bounds1011.Dense.colour, Bounds1011.Dense.proper⟩

theorem six : h3 6 ≤ 40 := realized40.bound

theorem iterated_six (t : ℕ) : h3 (6+t) ≤ 41*2^t-1 := by
  rw [show 6+t = 5+t+1 by omega]
  exact (realized40.iterate t).bound

#print axioms six
#print axioms iterated_six
end Bounds1013
