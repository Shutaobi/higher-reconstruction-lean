import HigherReconstruction.DiagonalBRTVConstructedProjectivePrintedInverseMarkData21
import HigherReconstruction.DiagonalBRTVInverseCokerMarkedArrowRead21

/-! The original q(α), ζ, and λ at the literal printed label. Infer
the single typed arrow value from the already-read PV isomorphism
before projecting its component and the actual arrow equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {s : Fibre k R F} {b : I → P k I}
variable (a : Affine F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
variable (p : ConstructedProjectiveQuartetInputs31 s)

def printedInverseFoldResidueArrowRead21 (hF : F ≠ 0) :=
  inverseCokerMarkedArrowRead21 (actualSYReferenceLiteralCokerFunctor31 k s a)
    (printedInverseHZeroFunctor21 p a) (p.inverseCokerLaw21 a)
    (printedInverseFoldPV21 (s:=s) a h hb hF)
    (printedInverseFoldPVArrow21 (s:=s) a h hb)
    (printedInverseFoldPV_homRead21 (s:=s) a h hb hF)

def printedInverseFoldCokerComponentFromArrow21 (hF : F ≠ 0) :=
  (printedInverseFoldResidueArrowRead21 a h hb p hF).component

def printedInverseFoldCokerComponentFromArrow_read21 (hF : F ≠ 0) :=
  (printedInverseFoldResidueArrowRead21 a h hb p hF).component_read

def printedInverseFoldResidue_arrow21 (hF : F ≠ 0) :=
  (printedInverseFoldResidueArrowRead21 a h hb p hF).arrow_lambda

#print axioms printedInverseFoldResidueArrowRead21
#print axioms printedInverseFoldCokerComponentFromArrow21
#print axioms printedInverseFoldCokerComponentFromArrow_read21
#print axioms printedInverseFoldResidue_arrow21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
end
