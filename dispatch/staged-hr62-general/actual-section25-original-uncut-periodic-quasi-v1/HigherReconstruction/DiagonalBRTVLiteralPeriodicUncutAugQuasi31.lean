import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceAug31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatAugQuasi31

/-! The actual original infinite periodic rows augment quasi to their
original Coker. This is a raw integer cochain statement: it uses
neither the finite Coker cap nor the zero-cap brutal cutoff. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower SYStalk
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool)

def actualLiteralFreeSourceUncutAug31 :
    Chain (actualNativeNegativeNatCochain31 (actualLiteralFreeSourceRows31 s Q a initial))
      (StalkComplex.single (actualLiteralConnectingCokerAt31 s Q initial 0)) :=
  actualNativeNegativeNatAug31 (actualLiteralFreeSourceRows31 s Q a initial)
    (actualLiteralConnectingCokerAt31 s Q initial 0) (actualLiteralFreeSliceProj31 s Q initial 0)
    (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)

theorem actualLiteralFreeSourceUncutAug_quasi31 :
    Quasi (actualLiteralFreeSourceUncutAug31 s Q a initial) :=
  actualNativeNegativeNatAug_quasi31 (actualLiteralFreeSourceRows31 s Q a initial)
    (actualLiteralConnectingCokerAt31 s Q initial 0) (actualLiteralFreeSliceProj31 s Q initial 0)
    (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)
    (actualLiteralFreeSliceProj_surjective31 s Q initial 0)
    (fun x => (actualLiteralFreeSliceAug_exact31 s Q initial x).mp)
    (fun j x => (actualLiteralFreeSliceDiff_exact31 s Q a initial j x).mp)

#print axioms actualLiteralFreeSourceUncutAug31
#print axioms actualLiteralFreeSourceUncutAug_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
