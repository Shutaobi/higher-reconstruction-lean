import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! Normalize the actual h action as maps X^(i+1) → X^i. The two
Koszul relations and exact strict-map compatibility are read on the very
same bounded carriers, in the indices used by a strict native cone. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem koszulBackDegree31 (i : ℤ) : target (i+1) (-1)=i := by rw [target_eq]; omega

def koszulBack31 (i : ℤ) : A.base.cochain.X (i+1) →ₗ[P k I] A.base.cochain.X i :=
  (castComponent A.base (koszulBackDegree31 i)).comp (A.action.h (i+1))

theorem koszulBack_square31 (i : ℤ) (x : A.base.cochain.X (i+1+1)) :
    koszulBack31 A i (koszulBack31 A (i+1) x) = 0 := by
  change castComponent A.base (koszulBackDegree31 i)
      (A.action.h (i+1) (castComponent A.base (koszulBackDegree31 (i+1)) (A.action.h (i+1+1) x))) = 0
  rw [homogeneous_cast,castComponent_trans]
  have h : compose A.action.h A.action.h (i+1+1) x = 0 :=
    congrArg (fun g : Homogeneous A.base A.base (-2) => g (i+1+1) x) A.action.hsq
  have he : target (i+1+1) (-2)=i := by rw [target_eq]; omega
  have h' := congrArg (castComponent A.base he) h
  rw [compose_eval,castComponent_trans,map_zero] at h'
  exact h'

theorem koszulBack_d31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    A.base.cochain.d i (koszulBack31 A i x) +
      koszulBack31 A (i+1) (A.base.cochain.d (i+1) x) = F • x := by
  change A.base.cochain.d i (castComponent A.base (koszulBackDegree31 i) (A.action.h (i+1) x)) +
      castComponent A.base (koszulBackDegree31 (i+1)) (A.action.h (i+1+1) (A.base.cochain.d (i+1) x)) = F • x
  rw [castComponent_d]
  have hd : (show A.base.cochain.X (i+1) from delta (-1) A.action.h (i+1) x) = F • x :=
    congrArg (fun g : Homogeneous A.base A.base 0 => g (i+1) x) A.action.dh
  have sgn : degreeSign (P k I) (-1) = (-1:P k I) := rfl
  rw [delta_eval,sgn,neg_smul,one_smul,sub_neg_eq_add] at hd
  exact hd

variable {A B : KoszulBounded31 F}

private theorem koszulChain_cast31 (f : Chain A.base.cochain B.base.cochain)
    {i j : ℤ} (e : i=j) (x : A.base.cochain.X i) :
    f.app j (castComponent A.base e x) = castComponent B.base e (f.app i x) := by
  subst j
  rfl

theorem koszulBack_map31 (f : A ⟶ B) (i : ℤ) (x : A.base.cochain.X (i+1)) :
    f.val.app i (koszulBack31 A i x) = koszulBack31 B i (f.val.app (i+1) x) := by
  change f.val.app i (castComponent A.base (koszulBackDegree31 i) (A.action.h (i+1) x)) =
    castComponent B.base (koszulBackDegree31 i) (B.action.h (i+1) (f.val.app (i+1) x))
  rw [koszulChain_cast31]
  exact congrArg (castComponent B.base (koszulBackDegree31 i)) (f.property (i+1) x)

#print axioms koszulBack_square31
#print axioms koszulBack_d31
#print axioms koszulBack_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
