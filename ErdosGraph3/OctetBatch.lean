import ErdosGraph3.OctetDead

/-!
# Checking extension lists in smaller batches

Partition the 56 cuts at the first row into eight lists of seven.
Concatenation of the eight verified outputs recovers exactly
the original search space, including the order of its elements.
-/

namespace Bounds811.Octet
open Finset

def batch (r : ℕ) (q : Quad) (xs : List ℕ) : List Star :=
  (xs.filter fun a => decide (r ≤ cap4 q.a q.b q.c a ∧ r ≤ cap4 q.a q.d q.e a ∧
    r ≤ cap4 q.b q.d q.f a)).flatMap fun a =>
  (cuts.filter fun b => decide (r ≤ cap5 q.a q.b q.c a b ∧
    r ≤ cap5 q.a q.d q.e a b ∧ r ≤ cap4 q.c q.e q.f b)).flatMap fun b =>
  (cuts.filter fun c => decide (r ≤ rank ⟨q.a,q.b,q.c,a,b,c⟩ ∧
    r ≤ cap5 q.b q.d q.f a c ∧ r ≤ cap5 q.c q.e q.f b c)).flatMap fun c =>
  (cuts.filter fun d => decide (r ≤ rank ⟨q.a,q.d,q.e,a,b,d⟩ ∧
    r ≤ rank ⟨q.b,q.d,q.f,a,c,d⟩ ∧ r ≤ rank ⟨q.c,q.e,q.f,b,c,d⟩) &&
    fifth q ⟨a,b,c,d⟩).map fun d => ⟨a,b,c,d⟩

def group0 : List ℕ := [7,11,13,14,19,21,22]
def group1 : List ℕ := [25,26,28,35,37,38,41]
def group2 : List ℕ := [42,44,49,50,52,56,67]
def group3 : List ℕ := [69,70,73,74,76,81,82]
def group4 : List ℕ := [84,88,97,98,100,104,112]
def group5 : List ℕ := [131,133,134,137,138,140,145]
def group6 : List ℕ := [146,148,152,161,162,164,168]
def group7 : List ℕ := [176,193,194,196,200,208,224]

theorem check_eight (r : ℕ) {L0 L1 L2 L3 L4 L5 L6 L7 : List Star}
    (h0 : batch r (seed r) group0 = L0)
    (h1 : batch r (seed r) group1 = L1)
    (h2 : batch r (seed r) group2 = L2)
    (h3 : batch r (seed r) group3 = L3)
    (h4 : batch r (seed r) group4 = L4)
    (h5 : batch r (seed r) group5 = L5)
    (h6 : batch r (seed r) group6 = L6)
    (h7 : batch r (seed r) group7 = L7)
    (h : dead r (seed r) 4 (L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7)) : excluded r := by
  have cutSplit : cuts = group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 := rfl
  change dead r (seed r) 4 (batch r (seed r) cuts)
  rw [cutSplit]
  have step (u v : List ℕ) :
      batch r (seed r) (u ++ v) = batch r (seed r) u ++ batch r (seed r) v := by
    simp only [batch,List.filter_append,List.flatMap_append]
  simp only [step,h0,h1,h2,h3,h4,h5,h6,h7]
  exact h

#print axioms check_eight
end Bounds811.Octet
