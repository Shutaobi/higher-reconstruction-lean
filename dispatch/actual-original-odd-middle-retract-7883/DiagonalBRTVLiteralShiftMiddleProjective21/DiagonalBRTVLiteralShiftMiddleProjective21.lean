import HigherReconstruction.DiagonalBRTVLiteralShiftOddBasisReconstruct31
import HigherReconstruction.FAClosed
import Mathlib.Algebra.Module.Projective

/-! The middle object of the *same* original R-linear signed shift
inclusion is a retract of a free module using its actual odd basis.
When R is local this finite projective is free. Injectivity in the
MCM Frobenius category is a separate published application, not module
injectivity over an arbitrary commutative R. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalShiftMiddleProjective_of_oddBasis21 {n : ℕ}
    (b : Module.Basis (Fin n) (P k I) (Q.size.part (P k I) (-1))) :
    Module.Projective R (s.literalShiftFreeCoh31 Q).M := by
  let i := literalShiftOddCoordinates31 s Q b
  let p := literalShiftOddBasisReconstruct31 s Q b
  have e : p.comp i = LinearMap.id :=
    LinearMap.ext (literalShiftOddBasisReconstruct_leftInverse31 s Q b)
  letI : Module.Free R (Fin n → R) := Module.Free.of_basis (Pi.basisFun R (Fin n))
  exact Module.Projective.of_split i p e

theorem literalShiftFreeCoh_projective21 : Module.Projective R (s.literalShiftFreeCoh31 Q).M := by
  classical
  let B := (Fold.basis Q.realize (-1)).map (selectIso Q.realize (-1))
  exact literalShiftMiddleProjective_of_oddBasis21 s Q (B.reindex (Fintype.equivFin _))

theorem literalShiftFreeCoh_freeFromOddRetract21 [IsLocalRing R] :
    Module.Free R (s.literalShiftFreeCoh31 Q).M := by
  letI : Module.Finite R (s.literalShiftFreeCoh31 Q).M := (s.literalShiftFreeCoh31 Q).finite
  letI : Module.Projective R (s.literalShiftFreeCoh31 Q).M := literalShiftFreeCoh_projective21 s Q
  exact _root_.HigherReconstruction.FiniteQuotient.Recognition.Periodic.free_projective

#print axioms literalShiftMiddleProjective_of_oddBasis21
#print axioms literalShiftFreeCoh_projective21
#print axioms literalShiftFreeCoh_freeFromOddRetract21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
