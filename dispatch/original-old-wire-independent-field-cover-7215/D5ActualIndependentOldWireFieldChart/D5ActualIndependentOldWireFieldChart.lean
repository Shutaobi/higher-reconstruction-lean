import D5ActualOriginalOldWireAffineField
import D5ActualIndependentOldWireSixCover
import HROriginalKMNativeSpecPushout

/-! Each chart of the actual old six-cover has the genuine field
pullback square over the same original Wire projection. The
chart coordinate ring uses precisely the verified original map. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalOldWireFieldFibre HROriginalKMNativeSpecPushout
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (rho : HROriginalWireBase.Surface K →+* F)

abbrev independentOldWireFieldChartRing (a : Option (Fin 5)) : Type u :=
  OriginalOldWireAffineField (originalSixChartScalar K a).hom rho

abbrev independentOldWireFieldChart (a : Option (Fin 5)) : Scheme.{u} :=
  Spec (CommRingCat.of (independentOldWireFieldChartRing K rho a))

def independentOldWireFieldChart_toOld (a : Option (Fin 5)) :
    independentOldWireFieldChart K rho a ⟶ Spec (originalSixChartRing K a) :=
  Spec.map (CommRingCat.ofHom (originalOldWireAffineField_source (originalSixChartScalar K a).hom rho))

def independentOldWireFieldChart_toField (a : Option (Fin 5)) :
    independentOldWireFieldChart K rho a ⟶ Spec (CommRingCat.of F) :=
  Spec.map (CommRingCat.ofHom (originalOldWireAffineField_scalar (originalSixChartScalar K a).hom rho))

theorem independentOldWireFieldChart_local_isPullback (a : Option (Fin 5)) :
    IsPullback (independentOldWireFieldChart_toOld K rho a) (independentOldWireFieldChart_toField K rho a)
      (independentOldWireSixIncl K a ≫ independentOldRawWireProjection K) (Spec.map (CommRingCat.ofHom rho)) := by
  rw [independentOldWireSixIncl_reads]
  exact nativeSpec_of_ring_pushout (originalOldWireAffineField_isPushout (originalSixChartScalar K a).hom rho)

#print axioms independentOldWireFieldChart_local_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
