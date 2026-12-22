import HigherReconstruction.DiagonalBRTVOriginalHZeroInvertibleOfSquare31
import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaHZero31

/-! The canonical ordinary arrow on the unchanged old S is selectable
from the actual Gamma inverse once an independent marked square is
supplied. In particular the source eta is not defined with the
already-known old S inverse or the old U.pv. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Common.add Common.mod Common.finite

private abbrev selectedGammaForSquare31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev selectedSForSquare31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
local notation "Γ'" => selectedGammaForSquare31 D
local notation "S'" => selectedSForSquare31 D

theorem actualSelectedAlphaSOldOfIndependentSquare31
    (eC : (Γ').obj (actualSelectedAlphaCoker31 E m) ≅ (S').obj (actualSelectedAlphaCoker31 E m))
    (eK : (Γ').obj (actualSelectedAlphaResidue31 R) ≅ (S').obj (actualSelectedAlphaResidue31 R))
    (h : (Γ').map (actualSelectedAlphaOrdinary31 E m) ≫ eK.hom =
      eC.hom ≫ (S').map (actualSelectedAlphaOrdinary31 E m)) :
    D.comparison.singular.model.dg.Invertible (D.comparison.singular.coh.fromMap
      (M:=(actualSelectedAlphaCoker31 E m).coh) (N:=(actualSelectedAlphaResidue31 R).coh)
      (actualSelectedAlphaOrdinary31 E m)) :=
  Table.originalHZero_invertibleOfSquare31 D.comparison.singular.model.dg Γ' S'
    (actualSelectedAlphaOrdinary31 E m) eC eK h
    (D.actualSelectedAlphaGamma_isIso31)

#print axioms actualSelectedAlphaSOldOfIndependentSquare31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
