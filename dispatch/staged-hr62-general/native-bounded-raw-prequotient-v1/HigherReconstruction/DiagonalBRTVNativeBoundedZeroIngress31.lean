import HigherReconstruction.DiagonalBRTVNativeBoundedZeroTable31
import HigherReconstruction.DiagonalBRTVStrictMarkedConePush31

/-! The defining strict dg ingress of the raw bounded prequotient is
the already verified length-zero inclusion on every original Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

def nativeBoundedZeroIngress31 :
    Table.StrictConeFunctor31 (nativeBoundedZeroTable31 k K) (nativeWordTable31 k K) id where
  map A B := wordZeroChain31 k K A B
  unit _ := rfl
  comp := by
    intro A B C p q n e y x
    exact nativeZeroMul_in31 k K e y x

#print axioms nativeBoundedZeroIngress31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
