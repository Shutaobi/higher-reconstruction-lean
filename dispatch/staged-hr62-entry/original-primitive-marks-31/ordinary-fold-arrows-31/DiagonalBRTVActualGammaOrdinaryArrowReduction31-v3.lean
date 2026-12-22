import HigherReconstruction.DiagonalBRTVActualGammaProjectionCoherence31
import HigherReconstruction.DiagonalBRTVActualFoldCokerArrowDecomposition31
import HigherReconstruction.DiagonalBRTVCommonMarkedOrlovProjection31

/-! Reduce the ordinary Γ/S comparison on the actual marked cokernels
to the corresponding literal closed (or raw closed) arrows, without
changing either functor or either of the two chosen η components. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open Periodic Characteristic.Upper DiagonalRight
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
private abbrev gammaReductionPotential31 (A : Equation k I R) (m : Morse k) :=
  (A.split m).normalized.potential
private abbrev gammaReductionPresentation31 (A : Equation k I R) (m : Morse k) :=
  BRTV.Source.presentation (A.split m) (A.chart m)
private abbrev gammaReductionInSing31 (U : Common E M K m) :=
  U.comparison.originalGammaInSing31 U.free.image
private abbrev gammaReductionS31 (U : Common E M K m) :=
  U.comparison.originalSProjection31
local notation "F" => gammaReductionPotential31 E m
local notation "s" => gammaReductionPresentation31 E m
local notation "𝒢" => gammaReductionInSing31 D
local notation "𝒬" => gammaReductionS31 D

/-- One selected pair of actual literal cokernel labels; all R-linear
maps are tested by actual degree-zero closed matrice(s). The comparison
is for the same η on both ends in both direction(s). -/
theorem actualGammaEntryCokerSquare_iff31 {Q T : Z2.Label F}
    (ηQ : (𝒢).obj ⟨(s).entryCok Q.down⟩ ≅ (𝒬).obj ⟨(s).entryCok Q.down⟩)
    (ηT : (𝒢).obj ⟨(s).entryCok T.down⟩ ≅ (𝒬).obj ⟨(s).entryCok T.down⟩) :
    (∀ (f : (⟨(s).entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨(s).entryCok T.down⟩),
      (𝒢).map f ≫ ηT.hom = ηQ.hom ≫ (𝒬).map f) ↔
    (∀ x : (ordinary F).model.dg.ZMap Q T 0,
      (𝒢).map (show (⟨(s).entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨(s).entryCok T.down⟩ from
          (s).onLiteralClosedCoker31 x) ≫ ηT.hom =
        ηQ.hom ≫ (𝒬).map (show (⟨(s).entryCok Q.down⟩ : OriginalCohCat31 R) ⟶ ⟨(s).entryCok T.down⟩ from
          (s).onLiteralClosedCoker31 x)) := by
  constructor
  · intro h x
    exact h ((s).onLiteralClosedCoker31 x)
  · intro h f
    let a := BRTV.Source.regular_fibre (E.split m) (E.split_nz m)
    simpa only [Fibre.literalActualCokerArrowLift31_coker] using h ((s).literalActualCokerArrowLift31 a f)

/-- Same reduction on the raw Fold cokernel labels, including the
primitive pair. This does not posit a naturality law for old U. -/
theorem actualGammaFoldCokerSquare_iff31 {X Y : (BRTV.free F).Obj}
    (ηX : (𝒢).obj ⟨(s).cokernel X⟩ ≅ (𝒬).obj ⟨(s).cokernel X⟩)
    (ηY : (𝒢).obj ⟨(s).cokernel Y⟩ ≅ (𝒬).obj ⟨(s).cokernel Y⟩) :
    (∀ (f : (⟨(s).cokernel X⟩ : OriginalCohCat31 R) ⟶ ⟨(s).cokernel Y⟩),
      (𝒢).map f ≫ ηY.hom = ηX.hom ≫ (𝒬).map f) ↔
    (∀ (g : Ar X Y 0) (hg : (H X Y).d 0 g = 0),
      (𝒢).map (show (⟨(s).cokernel X⟩ : OriginalCohCat31 R) ⟶ ⟨(s).cokernel Y⟩ from
          (s).foldClosedCokerMap31 g hg) ≫ ηY.hom =
        ηX.hom ≫ (𝒬).map (show (⟨(s).cokernel X⟩ : OriginalCohCat31 R) ⟶ ⟨(s).cokernel Y⟩ from
          (s).foldClosedCokerMap31 g hg)) := by
  constructor
  · intro h g hg
    exact h ((s).foldClosedCokerMap31 g hg)
  · intro h f
    let a := BRTV.Source.regular_fibre (E.split m) (E.split_nz m)
    obtain ⟨g,hg,he⟩ := (s).actualFoldCokerArrowLift31 a f
    simpa only [he] using h g hg

#print axioms actualGammaEntryCokerSquare_iff31
#print axioms actualGammaFoldCokerSquare_iff31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
