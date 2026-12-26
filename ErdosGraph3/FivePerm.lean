import ErdosGraph3.FiveWeights

/-!
# Permuting slots

The ten summands of the pointwise inequality all have the same
total. It suffices to prove this for four adjacent transpositions.
-/

namespace Bounds811.Five
variable {m : ℕ} {V : Type*} [Fintype V]

def step0 (F : Func m) : Func m
  | ((a,b,c),(d,e,f),(g,h,i),j) => F ((a,c,b),(e,d,f),(h,g,i),j)

def step1 (F : Func m) : Func m
  | ((a,b,c),(d,e,f),(g,h,i),j) => F ((b,a,c),(d,f,e),(g,i,h),j)

def step2 (F : Func m) : Func m
  | ((a,b,c),(d,e,f),(g,h,i),j) => F ((a,d,e),(b,c,f),(g,h,j),i)

def step3 (F : Func m) : Func m
  | ((a,b,c),(d,e,f),(g,h,i),j) => F ((a,b,c),(g,h,i),(d,e,f),j)

namespace Weights
variable (W : Weights m V)

theorem step0_total (F : Func m) : W.total (step0 F) = W.total F := by
  let π : Equiv.Perm (Slots V) := Equiv.mk
    (fun (x,y,z,u,v) => (y,x,z,u,v)) (fun (x,y,z,u,v) => (y,x,z,u,v))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm (Labels m) := Equiv.mk
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,c,b),(e,d,f),(h,g,i),j))
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,c,b),(e,d,f),(h,g,i),j))
    (fun _ => rfl) (fun _ => rfl)
  refine W.total_perm π σ (fun _ => rfl) ?_
  rintro ⟨x,y,z,u,v⟩ ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  dsimp [π,σ,weight,triangle,column]
  rw [W.symm x y a]
  ac_rfl

theorem step1_total (F : Func m) : W.total (step1 F) = W.total F := by
  let π : Equiv.Perm (Slots V) := Equiv.mk
    (fun (x,y,z,u,v) => (x,z,y,u,v)) (fun (x,y,z,u,v) => (x,z,y,u,v))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm (Labels m) := Equiv.mk
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((b,a,c),(d,f,e),(g,i,h),j))
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((b,a,c),(d,f,e),(g,i,h),j))
    (fun _ => rfl) (fun _ => rfl)
  refine W.total_perm π σ (fun _ => rfl) ?_
  rintro ⟨x,y,z,u,v⟩ ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  dsimp [π,σ,weight,triangle,column]
  rw [W.symm y z c]
  ac_rfl

theorem step2_total (F : Func m) : W.total (step2 F) = W.total F := by
  let π : Equiv.Perm (Slots V) := Equiv.mk
    (fun (x,y,z,u,v) => (x,y,u,z,v)) (fun (x,y,z,u,v) => (x,y,u,z,v))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm (Labels m) := Equiv.mk
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,d,e),(b,c,f),(g,h,j),i))
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,d,e),(b,c,f),(g,h,j),i))
    (fun _ => rfl) (fun _ => rfl)
  refine W.total_perm π σ (fun _ => rfl) ?_
  rintro ⟨x,y,z,u,v⟩ ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  dsimp [π,σ,weight,triangle,column]
  rw [W.symm z u f]
  ac_rfl

theorem step3_total (F : Func m) : W.total (step3 F) = W.total F := by
  let π : Equiv.Perm (Slots V) := Equiv.mk
    (fun (x,y,z,u,v) => (x,y,z,v,u)) (fun (x,y,z,u,v) => (x,y,z,v,u))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm (Labels m) := Equiv.mk
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,b,c),(g,h,i),(d,e,f),j))
    (fun ((a,b,c),(d,e,f),(g,h,i),j) => ((a,b,c),(g,h,i),(d,e,f),j))
    (fun _ => rfl) (fun _ => rfl)
  refine W.total_perm π σ (fun _ => rfl) ?_
  rintro ⟨x,y,z,u,v⟩ ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
  dsimp [π,σ,weight,triangle,column]
  rw [W.symm u v j]
  ac_rfl

theorem ten_total (D : Atlas m) :
    W.total (read10 D.ten) = 10 * W.total (read9 D.entry) := by
  have e : read10 D.ten =
        (plus (step2 (step1 (step0 (step2 (step1 (step3 (step2 (read9 D.entry))))))))
         (plus (step0 (step2 (step1 (step3 (step2 (read9 D.entry))))))
         (plus (step3 (step2 (step1 (step0 (step3 (step2 (read9 D.entry)))))))
         (plus (step3 (step2 (step1 (step0 (step1 (step2 (read9 D.entry)))))))
         (plus (step1 (step0 (step3 (step2 (read9 D.entry)))))
         (plus (step3 (step2 (read9 D.entry)))
         (plus (step1 (step0 (step1 (step2 (read9 D.entry)))))
         (plus (step1 (step2 (read9 D.entry)))
         (plus (step2 (step1 (step0 (read9 D.entry))))
         (step0 (read9 D.entry))))))))))) := by
    funext l
    rcases l with ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,i⟩,j⟩
    simp only [read10,Atlas.ten,plus,step0,step1,step2,step3,read9]
    ac_rfl
  rw [e]
  simp only [W.total_plus,W.step0_total,W.step1_total,W.step2_total,W.step3_total]
  ring

theorem indicator_swap :
    W.total (read9 (fun a b c _ _ _ g h i => rain a b c g h i)) = W.total indicator :=
  W.step3_total indicator

#print axioms ten_total
end Weights
end Bounds811.Five
