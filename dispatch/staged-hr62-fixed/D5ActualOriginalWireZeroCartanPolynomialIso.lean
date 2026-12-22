import D5ActualOriginalWireZeroCartanPushout
import D5GeoActualCartanWireFibreSpec

/-! The exact zero-Cartan scalar of the old independent Wire model and
the actual polynomial D5 Cartan fibre are two pushouts of the same
span, with both arrows retained. This does not compare the zero-fibre
resolution to a new resolution or identify its marked bundle. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Weyl Weyl.HROriginalWireCartan HROriginalKMOriginalCartanBase

universe u
variable (K : Type u) [Field K]

theorem originalCartanOrigin_eq_actualCartanParameterEval_zero :
    originalCartanOrigin K = actualCartanParameterEval (0 : Vec K) := rfl

theorem originalWirePolynomialZeroCartan_isPushout (i : K) (hi : i ^ 2 = -1) :
    IsPushout (CommRingCat.ofHom (originalBToSurface K))
      (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (actualWireCartanFibreRead K i hi (0 : Vec K)))
      (CommRingCat.ofHom (actualCartanFibreScalar (0 : Vec K))) := by
  rw [originalCartanOrigin_eq_actualCartanParameterEval_zero]
  exact actualWireCartanFibre_isPushout K i hi (0 : Vec K)

def originalWireZeroCartanPolynomialIso (i : K) (hi : i ^ 2 = -1) :
    CommRingCat.of (OriginalWireZeroCartanRing K) ≅
      CommRingCat.of (ActualCartanFibreRing (0 : Vec K)) :=
  (originalWireZeroCartan_isPushout K).flip.isoIsPushout _ _
    (originalWirePolynomialZeroCartan_isPushout K i hi)

theorem originalWireZeroCartanPolynomialIso_reads (i : K) (hi : i ^ 2 = -1) :
    CommRingCat.ofHom (originalWireZeroCartanQuotient K) ≫
      (originalWireZeroCartanPolynomialIso K i hi).hom =
        CommRingCat.ofHom (actualWireCartanFibreRead K i hi (0 : Vec K)) ∧
    CommRingCat.ofHom (originalWireZeroCartanConstant K) ≫
      (originalWireZeroCartanPolynomialIso K i hi).hom =
        CommRingCat.ofHom (actualCartanFibreScalar (0 : Vec K)) :=
  ⟨IsPushout.inl_isoIsPushout_hom (originalWireZeroCartan_isPushout K).flip
      (originalWirePolynomialZeroCartan_isPushout K i hi),
    IsPushout.inr_isoIsPushout_hom (originalWireZeroCartan_isPushout K).flip
      (originalWirePolynomialZeroCartan_isPushout K i hi)⟩

#print axioms originalCartanOrigin_eq_actualCartanParameterEval_zero
#print axioms originalWirePolynomialZeroCartan_isPushout
#print axioms originalWireZeroCartanPolynomialIso
#print axioms originalWireZeroCartanPolynomialIso_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
