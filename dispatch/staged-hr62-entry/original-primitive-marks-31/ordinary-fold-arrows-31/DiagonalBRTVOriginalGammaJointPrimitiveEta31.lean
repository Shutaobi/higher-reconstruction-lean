import HigherReconstruction.DiagonalBRTVActualGammaSplitMiddleEta31
import HigherReconstruction.DiagonalBRTVOriginalPrimitiveOrdinarySquares31
import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaHZero31
import HigherReconstruction.DiagonalBRTVActualGammaProjectionBoundary31

/-! One simultaneous ordinary η for the actual primitive inclusion and
α in the same original Γ/S realizations. The primitive and complement
matches come from Models.module. The middle and residue matches are
induced from them; no assertion is made about a separately prescribed
old residue match or the old Orlov route. -/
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
private abbrev primitiveGammaFunctor31 (X : Common E M K m) :=
  X.comparison.originalGammaInSing31 X.free.image
private abbrev primitiveSFunctor31 (X : Common E M K m) :=
  X.comparison.originalSProjection31
private abbrev actualPrimitiveCoh31 (E : Equation k I R) (m : Morse k) :=
  Source.Raw.rawPrimitivePartCoh31 (E.chart m)
private abbrev actualPrimitiveOrdInc31 (E : Equation k I R) (m : Morse k) :=
  Source.Raw.rawPrimitiveOrdinaryInc31 (E.chart m)
private abbrev actualPrimitiveOrdRet31 (E : Equation k I R) (m : Morse k) :=
  Source.Raw.rawPrimitiveOrdinaryRet31 (E.chart m)
private abbrev actualPrimitiveOrdSplit31 (E : Equation k I R) (m : Morse k) :=
  Source.Raw.rawPrimitiveOrdinaryRetInc31 (E.chart m)
local notation "𝒢" => primitiveGammaFunctor31 D
local notation "𝒬" => primitiveSFunctor31 D
local notation "P₀" => (⟨actualPrimitiveCoh31 E m⟩ : OriginalCohCat31 R)
local notation "X₀" => actualSelectedAlphaCoker31 E m
local notation "K₀" => actualSelectedAlphaResidue31 R
local notation "i₀" => actualPrimitiveOrdInc31 E m
local notation "r₀" => actualPrimitiveOrdRet31 E m
local notation "h₀" => actualPrimitiveOrdSplit31 E m
local notation "Q₀" => (⟨originalCohSplitComplement31 (i₀) (r₀) (h₀)⟩ : OriginalCohCat31 R)

def originalJointPrimitiveEta31 : (𝒢).obj (P₀) ≅ (𝒬).obj (P₀) :=
  Classical.choice (D.comparison.originalGammaProjection_object31 D.free.image (P₀))

def originalJointComplementEta31 : (𝒢).obj (Q₀) ≅ (𝒬).obj (Q₀) :=
  Classical.choice (D.comparison.originalGammaProjection_object31 D.free.image (Q₀))

def originalJointAlphaSourceEta31 : (𝒢).obj (X₀) ≅ (𝒬).obj (X₀) :=
  D.comparison.actualGammaSplitMiddleEta31 D.free.image (i₀) (r₀) (h₀)
    (D.originalJointPrimitiveEta31) (D.originalJointComplementEta31)

def originalJointResidueEta31 : (𝒢).obj (K₀) ≅ (𝒬).obj (K₀) :=
  D.actualSelectedAlphaGammaIso31.symm.trans
    (D.originalJointAlphaSourceEta31.trans D.actualSelectedAlphaSIso31)

theorem originalJointPrimitiveInc_square31 :
    (𝒢).map (X:=(P₀)) (Y:=(X₀)) (i₀) ≫ D.originalJointAlphaSourceEta31.hom =
      D.originalJointPrimitiveEta31.hom ≫ (𝒬).map (X:=(P₀)) (Y:=(X₀)) (i₀) :=
  D.comparison.actualGammaSplitMiddleEta31_inc D.free.image (i₀) (r₀) (h₀)
    D.originalJointPrimitiveEta31 D.originalJointComplementEta31

theorem originalJointPrimitiveRet_square31 :
    (𝒢).map (X:=(X₀)) (Y:=(P₀)) (r₀) ≫ D.originalJointPrimitiveEta31.hom =
      D.originalJointAlphaSourceEta31.hom ≫ (𝒬).map (X:=(X₀)) (Y:=(P₀)) (r₀) :=
  D.comparison.actualGammaSplitMiddleEta31_ret D.free.image (i₀) (r₀) (h₀)
    D.originalJointPrimitiveEta31 D.originalJointComplementEta31

theorem originalJointAlpha_square31 :
    (𝒢).map (actualSelectedAlphaOrdinary31 E m) ≫ D.originalJointResidueEta31.hom =
      D.originalJointAlphaSourceEta31.hom ≫ (𝒬).map (actualSelectedAlphaOrdinary31 E m) := by
  rw [← D.actualSelectedAlphaGammaIso31_hom, ← D.actualSelectedAlphaSIso31_hom]
  change D.actualSelectedAlphaGammaIso31.hom ≫ (D.actualSelectedAlphaGammaIso31.inv ≫
      (D.originalJointAlphaSourceEta31.hom ≫ D.actualSelectedAlphaSIso31.hom)) = _
  rw [← Category.assoc D.actualSelectedAlphaGammaIso31.hom D.actualSelectedAlphaGammaIso31.inv,
    Iso.hom_inv_id,Category.id_comp]

theorem originalJointPrimitiveAlpha_square31 :
    (𝒢).map ((show (P₀) ⟶ (X₀) from (i₀)) ≫ actualSelectedAlphaOrdinary31 E m) ≫
        D.originalJointResidueEta31.hom =
      D.originalJointPrimitiveEta31.hom ≫
        (𝒬).map ((show (P₀) ⟶ (X₀) from (i₀)) ≫ actualSelectedAlphaOrdinary31 E m) := by
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,D.originalJointAlpha_square31,
    ← Category.assoc ((𝒢).map (X:=(P₀)) (Y:=(X₀)) (i₀)),D.originalJointPrimitiveInc_square31,
    Category.assoc]

theorem originalJointPrimitiveAlpha_boundary31 :
    ∃ h : (D.comparison.singular.model.dg.hom
        ((𝒢).obj (P₀)).val ((𝒬).obj (K₀)).val).X (-1),
      (D.comparison.singular.model.dg.hom
        ((𝒢).obj (P₀)).val ((𝒬).obj (K₀)).val).d (-1) h =
        D.comparison.originalGammaProjectionDefect31 D.free.image
          D.originalJointPrimitiveEta31 D.originalJointResidueEta31
          ((show (P₀) ⟶ (X₀) from (i₀)) ≫ actualSelectedAlphaOrdinary31 E m) :=
  (D.comparison.originalGammaProjectionSquare31_iff_boundary D.free.image
    D.originalJointPrimitiveEta31 D.originalJointResidueEta31
    ((show (P₀) ⟶ (X₀) from (i₀)) ≫ actualSelectedAlphaOrdinary31 E m)).mp
      D.originalJointPrimitiveAlpha_square31

#print axioms originalJointPrimitiveInc_square31
#print axioms originalJointPrimitiveRet_square31
#print axioms originalJointAlpha_square31
#print axioms originalJointPrimitiveAlpha_boundary31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
