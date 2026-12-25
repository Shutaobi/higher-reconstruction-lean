import HigherReconstruction.PaperJoins.Sec085CanonicalOldGammaGradeIsLiteralStalk
import HigherReconstruction.PaperJoins.Sec085NativeSESTransportOnBothProjectionClasses

/- Use the already checked maps and the already checked native triangle;
there is no search through the concrete SY construction by rewriting a
dependent Triangle here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HigherReconstruction.Characteristic.K.HExt.Polar BRTV BRTV.Fibre SYStalk.OmegaCup31
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
attribute [local irreducible] actualSYReferenceSingularity31
variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
local notation "Sref" => actualSYReferenceSingularity31 k (R:=R)

theorem actualOriginalSYChosenStalkSESLaw85 : ActualOriginalSYStalkSES85 k R := by
  intro N T U i p hi hp hk
  exact actualTriangleOfTheseTwoLiteralReadings85 Sref N T U i p
    (actualOriginalSYChosenGradeIsLiteralStalk85 k R (N:=N) (T:=T) i)
    (actualOriginalSYChosenGradeIsLiteralStalk85 k R (N:=T) (T:=U) p)
    (actualNativeSESOnOriginalProjectionClasses85 (k:=k) (R:=R) N T U i p hi hp hk)

#print axioms actualOriginalSYChosenStalkSESLaw85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
