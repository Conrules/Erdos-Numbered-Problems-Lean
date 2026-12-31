import ErdosGraph3.EvenCircuitDual

/-!
# Projective directions for the ten-cycle construction

Write [a,b] for the two by two determinant. We use a
representative (1,t) at each finite direction t and (0,1)
at infinity. All calculations also apply in characteristics
two and three.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

def lo : Option F → F
  | none => 0
  | some _ => 1

def hi : Option F → F
  | none => 1
  | some d => d

def det (a b : Option F) := lo a*hi b-hi a*lo b

@[simp] lemma same (a : Option F) : det a a = 0 := by unfold det; ring

lemma swap (a b : Option F) : det a b = -det b a := by unfold det; ring

@[simp] lemma zero_iff : det a b = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [det,lo,hi,sub_eq_zero,eq_comm]

lemma nz (h : a ≠ b) : det a b ≠ 0 := mt zero_iff.mp h

lemma infinity (h : lo a = 0) : a = none := by
  cases a
  · rfl
  simp [lo] at h

lemma plucker (a b c d : Option F) :
    det a b * det c d - det a c * det b d + det a d * det b c = 0 := by
  unfold det
  ring

lemma coordinate (a b c : Option F) :
    lo b * det c a - lo c * det b a = -(lo a * det b c) := by
  unfold det
  ring

#print axioms zero_iff
#print axioms nz
#print axioms plucker
#print axioms coordinate
end Bounds572.Twist
