import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaHZero31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionBoundary31

/-! Fix the original residue match. The two actual inverses of α
induce the compatible source match on its actual cokernel. This proves
the selected square and its actual degree-minus-one boundary without
assuming naturality of previously chosen arbitrary source matches. -/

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
private abbrev selectedAlphaGammaFunctor31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev selectedAlphaSFunctor31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
local notation "𝒢" => selectedAlphaGammaFunctor31 D
local notation "𝒬" => selectedAlphaSFunctor31 D

def actualSelectedResidueEta31 :
    (𝒢).obj (actualSelectedAlphaResidue31 R) ≅ (𝒬).obj (actualSelectedAlphaResidue31 R) :=
  Classical.choice (D.comparison.originalGammaProjection_object31 D.free.image
    (actualSelectedAlphaResidue31 R))

def actualSelectedAlphaSourceEta31
    (eta : (𝒢).obj (actualSelectedAlphaResidue31 R) ≅ (𝒬).obj (actualSelectedAlphaResidue31 R)) :
    (𝒢).obj (actualSelectedAlphaCoker31 E m) ≅ (𝒬).obj (actualSelectedAlphaCoker31 E m) :=
  D.actualSelectedAlphaGammaIso31.trans (eta.trans D.actualSelectedAlphaSIso31.symm)

theorem actualSelectedAlphaEta_square31
    (eta : (𝒢).obj (actualSelectedAlphaResidue31 R) ≅ (𝒬).obj (actualSelectedAlphaResidue31 R)) :
    (𝒢).map (actualSelectedAlphaOrdinary31 E m) ≫ eta.hom =
    (D.actualSelectedAlphaSourceEta31 eta).hom ≫ (𝒬).map (actualSelectedAlphaOrdinary31 E m) := by
  rw [← D.actualSelectedAlphaGammaIso31_hom,← D.actualSelectedAlphaSIso31_hom]
  change D.actualSelectedAlphaGammaIso31.hom ≫ eta.hom =
    (D.actualSelectedAlphaGammaIso31.hom ≫ (eta.hom ≫ D.actualSelectedAlphaSIso31.inv)) ≫
      D.actualSelectedAlphaSIso31.hom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem actualSelectedAlphaEta_boundary31
    (eta : (𝒢).obj (actualSelectedAlphaResidue31 R) ≅ (𝒬).obj (actualSelectedAlphaResidue31 R)) :
    ∃ h : (D.comparison.singular.model.dg.hom
      ((𝒢).obj (actualSelectedAlphaCoker31 E m)).val ((𝒬).obj (actualSelectedAlphaResidue31 R)).val).X (-1),
      ((D.comparison.singular.model.dg.hom
        ((𝒢).obj (actualSelectedAlphaCoker31 E m)).val ((𝒬).obj (actualSelectedAlphaResidue31 R)).val).d (-1)) h =
        D.comparison.originalGammaProjectionDefect31 D.free.image
          (D.actualSelectedAlphaSourceEta31 eta) eta (actualSelectedAlphaOrdinary31 E m) :=
  (D.comparison.originalGammaProjectionSquare31_iff_boundary D.free.image
    (D.actualSelectedAlphaSourceEta31 eta) eta (actualSelectedAlphaOrdinary31 E m)).mp
      (D.actualSelectedAlphaEta_square31 eta)

#print axioms actualSelectedResidueEta31
#print axioms actualSelectedAlphaEta_square31
#print axioms actualSelectedAlphaEta_boundary31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
