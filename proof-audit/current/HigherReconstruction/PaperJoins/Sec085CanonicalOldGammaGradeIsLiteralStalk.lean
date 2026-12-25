import HigherReconstruction.PaperJoins.Sec085OriginalStalkLiteralAtMaskedProjection

/- A one-call specialization at the original reference. Sealing the
reference for elaboration prevents searching inside all bounded-complex
chains to compare the same projection with itself; it does not change
any kernel constant, proposition, or assumption. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open PointRecovery.Morita HigherReconstruction.Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre SYStalk.OmegaCup31 DiagonalClasses
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
attribute [local irreducible] actualSYReferenceSingularity31
variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
local notation "Sref" => actualSYReferenceSingularity31 k (R:=R)
local notation "Wold" => actualOriginalSYChosenWorld85 k R
local notation "Iold" => actualOriginalSYChosenRead85 k R
local notation "Γold" => actualOriginalSYStalkGamma85 k R
local notation "mold" => actualOriginalSYStalkReflexiveMark85 k R

theorem actualOriginalSYChosenGradeIsLiteralStalk85 {N T : BRTV.Coh R} (f : N.M →ₗ[R] T.M) :
    OriginalStalkIsLiteralAtProjection85 Sref N T f
      (actualChosenStalkGradedMap85 (k:=k) (R:=R) Wold Γold Iold mold N T f) :=
  actualOriginalStalkLiteralFromExpandedProjection85 Sref N T f
    (actualChosenStalkExpandedGradedMap85 (k:=k) (R:=R) Wold Γold Iold mold N T f)

#print axioms actualOriginalSYChosenGradeIsLiteralStalk85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end