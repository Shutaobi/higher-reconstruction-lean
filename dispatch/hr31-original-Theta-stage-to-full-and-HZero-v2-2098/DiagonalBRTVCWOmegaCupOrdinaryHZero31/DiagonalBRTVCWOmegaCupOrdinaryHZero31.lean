import HigherReconstruction.DiagonalBRTVCWOmegaCupOrdinaryFull31
import HigherReconstruction.DiagonalBRTVCWOmegaCupActualHZero31

/-! The original Θ gives the actual ordinary pre/post actions in the
full SY H⁰ quotient, including both units and the original
composition of ordinary chain maps. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open DiagonalTower (Chain)
open BoundedSingularHom (cochain thetaCycle)
open BoundedSingularPre (preFullChain)
open BoundedSingularPostStage (postFullChain31 post_singular_theta31)
open DiagonalClasses (H cls exacts onH onH_cls)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def boundedThetaHZero31 (f : Chain A.cochain B.cochain) : H (cochain k A B) 0 :=
  cls (cochain k A B) 0 (thetaCycle k f)

theorem boundedCupHZero_postTheta31 (a : H (cochain k A B) 0) (f : Chain B.cochain C.cochain) :
    boundedCupHZero31 k a (boundedThetaHZero31 k f) =
      onH (postFullChain31 k (A:=A) (B:=B) (C:=C) f) 0 a := by
  obtain ⟨x,rfl⟩ := (exacts (cochain k A B) 0).mkQ_surjective a
  rw [boundedThetaHZero31,boundedCupHZero_cls31,onH_cls]
  apply congrArg (cls (cochain k A C) 0)
  apply Subtype.ext
  exact boundedCupFull_postTheta31 k 0 x.val f

theorem boundedCupHZero_preTheta31 (f : Chain A.cochain B.cochain) (b : H (cochain k B C) 0) :
    boundedCupHZero31 k (boundedThetaHZero31 k f) b =
      onH (preFullChain k (A:=A) (B:=B) (C:=C) f) 0 b := by
  obtain ⟨x,rfl⟩ := (exacts (cochain k B C) 0).mkQ_surjective b
  rw [boundedThetaHZero31,boundedCupHZero_cls31,onH_cls]
  apply congrArg (cls (cochain k A C) 0)
  apply Subtype.ext
  exact boundedCupFull_preTheta31 k 0 f x.val

theorem boundedCupHZero_preUnit31 (a : H (cochain k A B) 0) :
    boundedCupHZero31 k (boundedThetaHZero31 k (Chain.id A.cochain)) a = a := by
  rw [boundedCupHZero_preTheta31]
  obtain ⟨x,rfl⟩ := (exacts (cochain k A B) 0).mkQ_surjective a
  rw [onH_cls]
  apply congrArg (cls (cochain k A B) 0)
  apply Subtype.ext
  exact boundedCupOrdinary_preId31 k A B 0 x.val

theorem boundedCupHZero_postUnit31 (a : H (cochain k A B) 0) :
    boundedCupHZero31 k a (boundedThetaHZero31 k (Chain.id B.cochain)) = a := by
  rw [boundedCupHZero_postTheta31]
  obtain ⟨x,rfl⟩ := (exacts (cochain k A B) 0).mkQ_surjective a
  rw [onH_cls]
  apply congrArg (cls (cochain k A B) 0)
  apply Subtype.ext
  exact boundedCupOrdinary_postId31 k A B 0 x.val

theorem boundedCupHZero_theta_comp31 (f : Chain A.cochain B.cochain) (g : Chain B.cochain C.cochain) :
    boundedCupHZero31 k (boundedThetaHZero31 k f) (boundedThetaHZero31 k g) =
      boundedThetaHZero31 k (Chain.comp g f) := by
  rw [boundedCupHZero_postTheta31,boundedThetaHZero31,boundedThetaHZero31,onH_cls]
  apply congrArg (cls (cochain k A C) 0)
  apply Subtype.ext
  exact post_singular_theta31 k f g

#print axioms boundedCupHZero_postTheta31
#print axioms boundedCupHZero_preTheta31
#print axioms boundedCupHZero_preUnit31
#print axioms boundedCupHZero_postUnit31
#print axioms boundedCupHZero_theta_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
