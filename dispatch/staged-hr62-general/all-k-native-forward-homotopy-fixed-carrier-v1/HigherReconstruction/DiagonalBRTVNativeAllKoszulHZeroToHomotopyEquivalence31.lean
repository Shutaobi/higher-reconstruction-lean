import HigherReconstruction.DiagonalBRTVNativeAllKoszulHomotopyClassInjective31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulHomotopyClassSurjective31
import Mathlib.CategoryTheory.Equivalence

/-! Package the verified fixed-carrier maps on the existing 5545
forward functor. Its original ingress factor supplies the object
isomorphisms. This file does not construct a reverse Quotient.lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] (F : P k I)

theorem nativeAllKoszulHZeroToHomotopy_faithful31 :
    (nativeAllKoszulHZeroToHomotopy31 F).Faithful where
  map_injective := by
    intro X Y f g h
    exact nativeAllKoszulHZeroToHomotopyClass_injective31 (A:=X.val) (B:=Y.val) h

theorem nativeAllKoszulHZeroToHomotopy_full31 :
    (nativeAllKoszulHZeroToHomotopy31 F).Full where
  map_surjective := by
    intro X Y
    exact nativeAllKoszulHZeroToHomotopyClass_surjective31 (A:=X.val) (B:=Y.val)

theorem nativeAllKoszulHZeroToHomotopy_essSurj31 :
    (nativeAllKoszulHZeroToHomotopy31 F).EssSurj where
  mem_essImage X := by
    let P := nativeKoszulHomotopyProjection31 F
    have hP : P.EssSurj := inferInstance
    obtain ⟨A,⟨i⟩⟩ := hP.mem_essImage X
    exact ⟨(nativeAllKoszulFullRawHZero31 F).obj A,
      ⟨(nativeAllKoszulRawToHomotopyFac31 F).app A ≪≫ i⟩⟩

theorem nativeAllKoszulHZeroToHomotopy_isEquivalence31 :
    (nativeAllKoszulHZeroToHomotopy31 F).IsEquivalence where
  faithful := nativeAllKoszulHZeroToHomotopy_faithful31 F
  full := nativeAllKoszulHZeroToHomotopy_full31 F
  essSurj := nativeAllKoszulHZeroToHomotopy_essSurj31 F

#print axioms nativeAllKoszulHZeroToHomotopy_faithful31
#print axioms nativeAllKoszulHZeroToHomotopy_full31
#print axioms nativeAllKoszulHZeroToHomotopy_essSurj31
#print axioms nativeAllKoszulHZeroToHomotopy_isEquivalence31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
