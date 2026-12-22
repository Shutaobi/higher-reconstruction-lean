import HigherReconstruction.PeifferActualNodeBoothThetaRegularCoeff31
import HigherReconstruction.DiagonalBRTVActualTableRawEndDG31

/-! Totalize the literal ordinary coefficient on the actual full-SY
regular-column label. This only packages already specified closed
cochains into the honest endomorphism algebra of that label. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open HHPrimitive.COS
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

def actualNodeBoothRawTarget31 : AlgebraDG k :=
  actualTableRawEndDG31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)

def actualNodeBoothRawIn31 (n : ℤ) :
    ((actualNodeBoothSYTable31 k).hom (actualNodeBoothRegularColumnStalk31 k)
      (actualNodeBoothRegularColumnStalk31 k)).X n →ₗ[k] (actualNodeBoothRawTarget31 k).T :=
  actualTableRawEndIn31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k) n

def actualNodeBoothRawCoeffLinear31 :
    ActualNodeBoothLambda31 k →ₗ[k] (actualNodeBoothRawTarget31 k).T where
  toFun a := actualNodeBoothRawIn31 k 0 (actualNodeBoothRegularThetaCoeff31 k a).val
  map_add' a b :=
    (congrArg (actualNodeBoothRawIn31 k 0) (actualNodeBoothRegularThetaCoeff_add31 k a b)).trans
      (map_add (actualNodeBoothRawIn31 k 0) _ _)
  map_smul' r a := by
    have e :=
      (congrArg (actualNodeBoothRawIn31 k 0) (actualNodeBoothRegularThetaCoeff_smul31 k r a)).trans
        (map_smul (actualNodeBoothRawIn31 k 0) r (actualNodeBoothRegularThetaCoeff31 k a).val)
    simpa only [RingHom.id_apply] using e

def actualNodeBoothRawCoeff31 :
    ActualNodeBoothLambda31 k →ₐ[k] (actualNodeBoothRawTarget31 k).T :=
  AlgHom.ofLinearMap (actualNodeBoothRawCoeffLinear31 k)
    ((congrArg (actualNodeBoothRawIn31 k 0) (actualNodeBoothRegularThetaCoeff_one31 k)).trans
      (actualTableRawEndIn_one31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)))
    (by
      intro a b
      exact ((congrArg (actualNodeBoothRawIn31 k 0) (actualNodeBoothRegularThetaCoeff_mul31 k a b)).trans
        (actualTableRawEndIn_mul31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
          (rfl : (0:ℤ)+0=0) (actualNodeBoothRegularThetaCoeff31 k a).val
          (actualNodeBoothRegularThetaCoeff31 k b).val).symm))

theorem actualNodeBoothRawCoeff_grade31 (a : ActualNodeBoothLambda31 k) :
    actualNodeBoothRawCoeff31 k a ∈ (actualNodeBoothRawTarget31 k).W 0 :=
  actualTableRawEndIn_grade31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    0 (actualNodeBoothRegularThetaCoeff31 k a).val

theorem actualNodeBoothRawCoeff_d31 (a : ActualNodeBoothLambda31 k) :
    (actualNodeBoothRawTarget31 k).d (actualNodeBoothRawCoeff31 k a) = 0 := by
  have h := actualTableRawEndIn_d31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    0 (actualNodeBoothRegularThetaCoeff31 k a).val
  have hz : ((actualNodeBoothSYTable31 k).hom (actualNodeBoothRegularColumnStalk31 k)
      (actualNodeBoothRegularColumnStalk31 k)).d 0 (actualNodeBoothRegularThetaCoeff31 k a).val = 0 :=
    (actualNodeBoothRegularThetaCoeff31 k a).property
  rw [hz,map_zero] at h
  exact h

#print axioms actualNodeBoothRawCoeff31
#print axioms actualNodeBoothRawCoeff_grade31
#print axioms actualNodeBoothRawCoeff_d31
end HigherReconstruction.ResidueDual.Node
