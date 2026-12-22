import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaEtaBoundary31
import HigherReconstruction.DiagonalBRTVSelectedCommonCohWordRead31

/-!
For the already induced selected eta (with the actual residue eta
fixed), the inverse square uses the same inverse from the common
ordinary localization. Compare the isomorphisms by their literal
forward arrow, rather than re-choosing the old inverse.
-/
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
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Common.add Common.mod Common.finite
private abbrev commonInverseGammaFunctor31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev commonInverseSFunctor31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
local notation "𝒢" => commonInverseGammaFunctor31 D
local notation "𝒬" => commonInverseSFunctor31 D
local notation "C₀" => actualSelectedAlphaCoker31 E m
local notation "N₀" => actualSelectedAlphaResidue31 R
local notation "α" => actualSelectedAlphaOrdinary31 E m

/-- These are two wrappers around the very same original table and
its same degree-zero classes, not an intervening comparison model. -/
private def commonProjectionHZeroWrap31 (S : Singularity k R) :
    OriginalTableHZero31 S.model ⥤ Table.OriginalHZeroObj31 S.model.dg where
  obj A := ⟨A.obj⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def actualSelectedCommonSIso31 : (𝒬).obj C₀ ≅ (𝒬).obj N₀ :=
  (commonProjectionHZeroWrap31 D.comparison.singular).mapIso
    (selectedCohOriginalIso31 (BRTV.Source.presentation (E.split m) (E.chart m))
      (E.split m).normalized.chart.h (E.split m).normalized.chart.hb
      D.comparison.singular D.marked.pv (parameters k I)
      ((E.split m).preserves_nonzero (E.split_nz m)))

theorem actualSelectedCommonSIso31_hom : D.actualSelectedCommonSIso31.hom = (𝒬).map α := rfl

theorem actualSelectedCommonSIso_eq31 :
    D.actualSelectedCommonSIso31 = D.actualSelectedAlphaSIso31 := by
  apply Iso.ext
  exact D.actualSelectedCommonSIso31_hom.trans D.actualSelectedAlphaSIso31_hom.symm

theorem actualSelectedAlphaEta_inverseSquare31
    (eta : (𝒢).obj N₀ ≅ (𝒬).obj N₀) :
    D.actualSelectedAlphaGammaIso31.inv ≫ (D.actualSelectedAlphaSourceEta31 eta).hom =
      eta.hom ≫ D.actualSelectedCommonSIso31.inv := by
  rw [D.actualSelectedCommonSIso_eq31]
  change D.actualSelectedAlphaGammaIso31.inv ≫
      (D.actualSelectedAlphaGammaIso31.hom ≫ (eta.hom ≫ D.actualSelectedAlphaSIso31.inv)) =
    eta.hom ≫ D.actualSelectedAlphaSIso31.inv
  rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]

#print axioms actualSelectedCommonSIso31_hom
#print axioms actualSelectedCommonSIso_eq31
#print axioms actualSelectedAlphaEta_inverseSquare31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
