import HigherReconstruction.DiagonalBRTVActualKoszulDerivedAffine31
import HigherReconstruction.DiagonalBRTVActualSYBRTVTwoTermFoldInverse31

/-! The genuine original inverse comparison still needs the same dg
route and literal two-term fold readback. Its R to K derived comparison
is no longer input data on the original affine chart. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

def actualSYBRTVInverseCokerLawFromAffineTwoTermRead31
    (ψ : actualSYBRTVInverseDGRoute31 k F R)
    (witness : ActualSYBRTVTwoTermFoldRead31 k s
      (s.nativeKoszulDerived_isEquivalence_affine31 a) ψ) :
    actualSYBRTVInverseCokerLaw31 k s a ψ :=
  actualSYBRTVInverseCokerLawFromTwoTermRead31 k s a
    (s.nativeKoszulDerived_isEquivalence_affine31 a) ψ witness

#print axioms actualSYBRTVInverseCokerLawFromAffineTwoTermRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
