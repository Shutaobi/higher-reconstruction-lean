import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutRows31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceCap31

/-! Use the same original parity free rows for both the brutal slice
and the finite capped slice. The cap is literally the next Coker,
with its original inclusion, not a chosen projective proxy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F)
variable (initial : Bool)

def actualLiteralFreeSourceRows31 : ActualNativeNegativeNatRows31 R where
  term := actualLiteralFreeSliceAt31 s Q initial
  d := actualLiteralFreeSliceDiff31 s Q initial
  square := actualLiteralFreeSliceDiff_square31 s Q a initial

def actualLiteralFreeSourceCap31 (n : ℕ) :
    ActualNativeNegativeNatCap31 (actualLiteralFreeSourceRows31 s Q a initial) n where
  extra := actualLiteralConnectingCokerAt31 s Q initial (n+1)
  into := actualLiteralFreeSliceCap31 s Q initial n
  square := by
    intro j e
    subst n
    intro x
    exact actualLiteralFreeSliceDiff_cap31 s Q a initial j x

def actualLiteralFreeSourceBrutalRows31 (n : ℕ) : ActualNativeNegativeNatRows31 R :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutRows31 T n (actualNativeNegativeNatZeroCap31 T n)

def actualLiteralFreeSourceCappedRows31 (n : ℕ) : ActualNativeNegativeNatRows31 R :=
  let T := actualLiteralFreeSourceRows31 s Q a initial
  actualNativeNegativeNatCutRows31 T n (actualLiteralFreeSourceCap31 s Q a initial n)

#print axioms actualLiteralFreeSourceRows31
#print axioms actualLiteralFreeSourceCap31
#print axioms actualLiteralFreeSourceBrutalRows31
#print axioms actualLiteralFreeSourceCappedRows31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
