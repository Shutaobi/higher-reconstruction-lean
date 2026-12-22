import D5ActualIndependentOldWireFieldChart
import HROriginalKMNativeBaseChangeAtlasCartesian

/-! Glue exactly the old six independent open charts after pullback
by a field point of the original Wire. The existing all-test-scheme
comparison yields the actual global Cartesian square and its cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMNativeBaseChangeAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]
variable {F : Type u} [Field F] (rho : HROriginalWireBase.Surface K →+* F)

def independentOldWireFieldData : ChartData (independentOldWireSixCover K)
    (independentOldRawWireProjection K) (Spec.map (CommRingCat.ofHom rho)) where
  chart := independentOldWireFieldChart K rho
  old := independentOldWireFieldChart_toOld K rho
  scalar := independentOldWireFieldChart_toField K rho
  localCartesian := independentOldWireFieldChart_local_isPullback K rho

local notation "d" => independentOldWireFieldData K rho

abbrev independentOldWireFieldFibre : Scheme.{u} := nativeBaseChanged d

abbrev independentOldWireFieldFibre_toOld :
    independentOldWireFieldFibre K rho ⟶ independentOldRawScheme K :=
  nativeBaseChangeToOld d

abbrev independentOldWireFieldFibre_toField :
    independentOldWireFieldFibre K rho ⟶ Spec (CommRingCat.of F) :=
  nativeBaseChangeToBase d

theorem independentOldWireFieldFibre_isPullback :
    IsPullback (independentOldWireFieldFibre_toOld K rho) (independentOldWireFieldFibre_toField K rho)
      (independentOldRawWireProjection K) (Spec.map (CommRingCat.ofHom rho)) :=
  nativeBaseChange_isPullback d

def independentOldWireFieldChartIncl (a : Option (Fin 5)) :
    independentOldWireFieldChart K rho a ⟶ independentOldWireFieldFibre K rho :=
  nativeBaseChangeChartIncl d a

theorem independentOldWireFieldChartIncl_reads_field (a : Option (Fin 5)) :
    independentOldWireFieldChartIncl K rho a ≫ independentOldWireFieldFibre_toField K rho =
      independentOldWireFieldChart_toField K rho a :=
  nativeBaseChangeToBase_reads d a

theorem independentOldWireFieldChartIncl_isPullback (a : Option (Fin 5)) :
    IsPullback (independentOldWireFieldChartIncl K rho a) (independentOldWireFieldChart_toOld K rho a)
      (independentOldWireFieldFibre_toOld K rho) (independentOldWireSixIncl K a) :=
  nativeBaseChangeChart_actualPullback d a

def independentOldWireFieldFibreCover : Scheme.OpenCover.{0} (independentOldWireFieldFibre K rho) :=
  nativeBaseChangeOpenCover d

#print axioms independentOldWireFieldFibre_isPullback
#print axioms independentOldWireFieldChartIncl_reads_field
#print axioms independentOldWireFieldChartIncl_isPullback
#print axioms independentOldWireFieldFibreCover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
