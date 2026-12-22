import HigherReconstruction.DiagonalBRTVOriginalFixedWholeSplit31
import HigherReconstruction.DiagonalBRTVOriginalSelectedAlphaEtaBoundary31
import HigherReconstruction.DiagonalBRTVOriginalPrimitiveOrdinarySquares31

/-! Keep the fixed residue η and the exact whole η induced by α.
Only this actual p₀ readback is asked for on the whole; the primitive
η is then forced by the checked split. A separately prescribed
primitive η is not silently replaced. -/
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
private abbrev fixedPrimitiveGamma31 (D : Common E M K m) :=
  D.comparison.originalGammaInSing31 D.free.image
private abbrev fixedPrimitiveS31 (D : Common E M K m) :=
  D.comparison.originalSProjection31
private abbrev fixedPrimitiveObj31 (E : Equation k I R) (m : Morse k) : OriginalCohCat31 R :=
  ⟨Source.Raw.rawPrimitivePartCoh31 (E.chart m)⟩
private abbrev fixedPrimitiveInc31 (E : Equation k I R) (m : Morse k) :
    fixedPrimitiveObj31 E m ⟶ actualSelectedAlphaCoker31 E m :=
  Source.Raw.rawPrimitiveOrdinaryInc31 (E.chart m)
private abbrev fixedPrimitiveRet31 (E : Equation k I R) (m : Morse k) :
    actualSelectedAlphaCoker31 E m ⟶ fixedPrimitiveObj31 E m :=
  Source.Raw.rawPrimitiveOrdinaryRet31 (E.chart m)
private abbrev fixedPrimitiveProj31 (E : Equation k I R) (m : Morse k) :
    actualSelectedAlphaCoker31 E m ⟶ actualSelectedAlphaCoker31 E m :=
  Source.Raw.rawPrimitiveOrdinaryProj31 (E.chart m)
local notation "𝒢" => fixedPrimitiveGamma31 D
local notation "𝒬" => fixedPrimitiveS31 D
local notation "P₀" => fixedPrimitiveObj31 E m
local notation "K₀" => actualSelectedAlphaResidue31 R
local notation "i₀" => fixedPrimitiveInc31 E m
local notation "r₀" => fixedPrimitiveRet31 E m
local notation "p₀" => fixedPrimitiveProj31 E m

variable (eta : (𝒢).obj (K₀) ≅ (𝒬).obj (K₀))
private abbrev fixedAlphaWholeEta31 (D : Common E M K m)
    (eta : (fixedPrimitiveGamma31 D).obj (K₀) ≅ (fixedPrimitiveS31 D).obj (K₀)) :=
  D.actualSelectedAlphaSourceEta31 eta
local notation "η₀" => fixedAlphaWholeEta31 D eta

def originalFixedPrimitiveProjReadback31 : Prop :=
  (𝒢).map (p₀) ≫ (η₀).hom = (η₀).hom ≫ (𝒬).map (p₀)

private theorem fixedPrimitiveGamma_back31 :
    (𝒢).map (i₀) ≫ (𝒢).map (r₀) = 𝟙 ((𝒢).obj (P₀)) := by
  rw [← Functor.map_comp]
  exact (congrArg (fun f : (P₀) ⟶ (P₀) => (𝒢).map f)
    (Source.Raw.rawPrimitiveOrdinaryRetInc31 (E.chart m))).trans ((𝒢).map_id (P₀))

private theorem fixedPrimitiveS_back31 :
    (𝒬).map (i₀) ≫ (𝒬).map (r₀) = 𝟙 ((𝒬).obj (P₀)) := by
  rw [← Functor.map_comp]
  exact (congrArg (fun f : (P₀) ⟶ (P₀) => (𝒬).map f)
    (Source.Raw.rawPrimitiveOrdinaryRetInc31 (E.chart m))).trans ((𝒬).map_id (P₀))

private theorem fixedPrimitiveProjIntertwine31 (h : D.originalFixedPrimitiveProjReadback31 eta) :
    ((𝒢).map (r₀) ≫ (𝒢).map (i₀)) ≫ (η₀).hom =
      (η₀).hom ≫ ((𝒬).map (r₀) ≫ (𝒬).map (i₀)) := by
  rw [← Functor.map_comp,← Functor.map_comp]
  exact (show (𝒢).map (r₀ ≫ i₀) ≫ (η₀).hom = (η₀).hom ≫ (𝒬).map (r₀ ≫ i₀) from by
    have h' : (p₀) = (r₀) ≫ (i₀) := Source.Raw.rawPrimitiveOrdinaryProj31_comp (E.chart m)
    change (𝒢).map (p₀) ≫ (η₀).hom = (η₀).hom ≫ (𝒬).map (p₀) at h
    rwa [h'] at h)

def originalFixedPrimitiveEta31 (h : D.originalFixedPrimitiveProjReadback31 eta) :
    (𝒢).obj (P₀) ≅ (𝒬).obj (P₀) :=
  originalFixedWholeSplitIso31 ((𝒢).map (i₀)) ((𝒢).map (r₀)) ((𝒬).map (i₀)) ((𝒬).map (r₀))
    (D.fixedPrimitiveGamma_back31) (D.fixedPrimitiveS_back31) (η₀) (D.fixedPrimitiveProjIntertwine31 eta h)

theorem originalFixedPrimitiveInc_square31 (h : D.originalFixedPrimitiveProjReadback31 eta) :
    (𝒢).map (i₀) ≫ (η₀).hom = (D.originalFixedPrimitiveEta31 eta h).hom ≫ (𝒬).map (i₀) :=
  (originalFixedWholeSplitIso31_inc ((𝒢).map (i₀)) ((𝒢).map (r₀)) ((𝒬).map (i₀)) ((𝒬).map (r₀))
    (D.fixedPrimitiveGamma_back31) (D.fixedPrimitiveS_back31) (η₀) (D.fixedPrimitiveProjIntertwine31 eta h)).symm

theorem originalFixedPrimitiveRet_square31 (h : D.originalFixedPrimitiveProjReadback31 eta) :
    (𝒢).map (r₀) ≫ (D.originalFixedPrimitiveEta31 eta h).hom = (η₀).hom ≫ (𝒬).map (r₀) :=
  originalFixedWholeSplitIso31_ret ((𝒢).map (i₀)) ((𝒢).map (r₀)) ((𝒬).map (i₀)) ((𝒬).map (r₀))
    (D.fixedPrimitiveGamma_back31) (D.fixedPrimitiveS_back31) (η₀) (D.fixedPrimitiveProjIntertwine31 eta h)

theorem originalFixedPrimitiveAlpha_square31 (h : D.originalFixedPrimitiveProjReadback31 eta) :
    (𝒢).map ((i₀) ≫ actualSelectedAlphaOrdinary31 E m) ≫ eta.hom =
      (D.originalFixedPrimitiveEta31 eta h).hom ≫ (𝒬).map ((i₀) ≫ actualSelectedAlphaOrdinary31 E m) := by
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,D.actualSelectedAlphaEta_square31 eta,
    ← Category.assoc ((𝒢).map (i₀)),D.originalFixedPrimitiveInc_square31 eta h,Category.assoc]

#print axioms originalFixedPrimitiveEta31
#print axioms originalFixedPrimitiveInc_square31
#print axioms originalFixedPrimitiveRet_square31
#print axioms originalFixedPrimitiveAlpha_square31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
