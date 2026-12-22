import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceCut31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatBrutalProjective31

/-! Same original literal periodic rows as native bounded complexes,
with the actual Coker cap on one and the zero cap on the brutal one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

def actualLiteralFreeSourceBrutal31 : BoundedCoh R :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutBounded31 T n (actualNativeNegativeNatZeroCap31 T n)

def actualLiteralFreeSourceCapped31 : BoundedCoh R :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutBounded31 T n (actualLiteralFreeSourceCap31 s Q a initial n)

theorem actualLiteralFreeSourceBrutal_projective31 :
    NativeBoundedProjective31 (actualLiteralFreeSourceBrutal31 s Q a initial n) :=
  actualNativeNegativeNatBrutal_projective31 (actualLiteralFreeSourceRows31 s Q a initial) n
    (actualLiteralFreeSliceAt_projective31 s Q initial)

#print axioms actualLiteralFreeSourceBrutal31
#print axioms actualLiteralFreeSourceCapped31
#print axioms actualLiteralFreeSourceBrutal_projective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
