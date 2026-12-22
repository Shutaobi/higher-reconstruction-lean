import HROriginalKMSpecAtlasFaithfulAgreement
import HROriginalKMNamedSixPairSeparation

/-! Actual target used for raw original graph comparison.  Every
affine and overlap is the original already constructed named six
scheme, and every product is over the exact same marked Surface. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixFaithfulTarget

open HROriginalKMSpecAtlasFaithfulAgreement HROriginalKMNamedSixPairSeparation
open HROriginalKMSixChartSurfaceRingDiagram HROriginalSecondSixthGlue HROriginalFirstWire W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance namedSixOriginalSurfaceRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)

def originalSixWireProjection : literalSixChartScheme K ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  literalSixChartToFirst K ≫ toOriginalHypersurface K

private theorem namedSix_open (a : Option (Fin 5)) : IsOpenImmersion (originalSixChartOpen K a) := by
  cases a with
  | none => exact literalSixChartIncl_open K none
  | some r => exact literalSixChartIncl_open K (some r)

private theorem namedSix_cover (x : literalSixChartScheme K) :
    ∃ (a : Option (Fin 5)) (z : Spec (originalSixChartRing K a)), (originalSixChartOpen K a).base z = x := by
  obtain ⟨a, z, hz⟩ := literalSixChartCover K x
  cases a with
  | none => exact ⟨none, z, hz⟩
  | some a => exact ⟨some a, z, hz⟩

def originalSixPairFaithfulTarget : HROriginalKMSpecAtlasFaithfulAgreement.Data.{u,0} (CommRingCat.of (HROriginalWireBase.Surface K)) (originalSixWireProjection K) where
  I := Option (Fin 5)
  charts := originalSixChartRing K
  incl := originalSixChartOpen K
  incl_open := namedSix_open K
  covers := namedSix_cover K
  scalar := originalSixChartScalar K
  over a := (originalSixChartRing_actual_projection K a).symm
  pair a b := {
    C := originalSixPairRing K a b
    P := originalSixPairProduct K a b
    a := originalSixPairFstRing K a b
    b := originalSixPairSndRing K a b
    aP := originalSixPairProductLeft K a b
    bP := originalSixPairProductRight K a b
    actual := originalSixPairRing_native_pullback K a b
    product := originalSixPairProduct_isPushout K a b
    toOverlap := originalSixPairProductToOverlap K a b
    reads_a := originalSixPairProductToOverlap_left K a b
    reads_b := originalSixPairProductToOverlap_right K a b
    surjective := originalSixPairProductToOverlap_surjective K a b
  }

#print axioms originalSixPairFaithfulTarget

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixFaithfulTarget
