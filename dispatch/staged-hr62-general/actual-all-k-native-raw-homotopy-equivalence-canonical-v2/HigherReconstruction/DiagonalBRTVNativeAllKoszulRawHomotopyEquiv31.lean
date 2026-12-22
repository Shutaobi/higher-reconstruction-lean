import HigherReconstruction.DiagonalBRTVNativeAllKoszulHZeroToHomotopyEquivalence31

/-! The actual native raw H⁰ equivalence, keeping the already verified
forward functor. The inverse is the ordinary inverse of that equivalence,
not a second hand-built dependent quotient lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] (F : P k I)

def nativeAllKoszulRawHomotopyEquiv31 :
    Table.OriginalHZeroObj31 (actualKoszulCohsTable31 F) ≌ NativeKoszulHomotopyCat31 F := by
  letI : (nativeAllKoszulHZeroToHomotopy31 F).IsEquivalence :=
    nativeAllKoszulHZeroToHomotopy_isEquivalence31 F
  exact (nativeAllKoszulHZeroToHomotopy31 F).asEquivalence

theorem nativeAllKoszulRawHomotopyEquiv_functor31 :
    (nativeAllKoszulRawHomotopyEquiv31 F).functor = nativeAllKoszulHZeroToHomotopy31 F := rfl

#print axioms nativeAllKoszulRawHomotopyEquiv31
#print axioms nativeAllKoszulRawHomotopyEquiv_functor31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
