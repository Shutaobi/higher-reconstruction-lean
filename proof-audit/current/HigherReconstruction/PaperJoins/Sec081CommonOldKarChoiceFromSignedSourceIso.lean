import HigherReconstruction.PaperJoins.Sec081KarMarkedSignedSourceIso81
import HigherReconstruction.PaperJoins.Sec081KarSourceSameUnitTiltsTransport
import HigherReconstruction.PaperJoins.Sec081ActualCanonicalBundleTransportIsoUnit

/-! The common old packet is assembled from the independently selected
Kar/VdB bundle on the original marked graph itself. The exact same chosen
U goes through both the original End/e₀ transport and tilting transport; no
target End presentation or target tilting proposition is another premise.
The independently supplied over-wire scheme isomorphism is the geometric
identification of the original marked simultaneous resolution. The actual
source universal signed diagram and derived equivalence are independently
stated inputs on that model; no assertion of its target End is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HROriginalKMPrincipalRingScheme
open Moment.Transfer.Extending
open HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open CategoryTheory.Limits


universe u v w
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
variable {K : Type u} [Field K] [CharZero K] (G : OverWire K)
variable (ρ : G.carrier ⟶ Spec (CommRingCat.of (ActualCBHAffineTraceBase K)))

def nativeOriginalOldKarChoiceFromSignedSourceIso81
    {Psrc : Type u} [Ring Psrc] [Algebra (ActualCBHAffineTraceBase K) Psrc]
    (D : Extended (signedCartan K) Psrc) (hD : Universal D)
    (hρ : ρ = readNamedParameter G) (U : G.carrier.Modules)
    (point : NativeActualTPointwiseSplit U (⊤ : G.carrier.Opens))
    (j : nativeStructureModule G.carrier ⟶ U)
    (p : U ⟶ nativeStructureModule G.carrier)
    (hs : j ≫ p = 𝟙 _)
    (α : letI := sourceTraceEnd G ρ U
      Psrc ≃ₐ[ActualCBHAffineTraceBase K] (End U)ᵐᵒᵖ)
    (h₀ : MulOpposite.unop (α (D.E none)) = p ≫ j)
    {D₀ D₁ : Type v} [Category.{w} D₀] [Category.{w} D₁] [HasZeroMorphisms D₁]
    (R₀ : NativeActualSchemeDerivedQCRead81 G.carrier D₀)
    (R₁ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) D₁)
    (tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))
    (read : NativeActualAffineDerivedOrdinaryRead81 G.independentIso.hom
      R₀.degree R₁.degree R₀.shift R₁.shift
      ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩)
    (unit : (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩) ≅
      read.push.obj (read.pull.obj (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩))) :
    NativeActualCommonOldKarChoice81.{u,v,w} K := by
  let U' := transportedBundle G U
  let points := nativeActualTransportPointwiseFrames_top G.independentIso point
  let V : NativeActualQCModules (independentOldRawScheme K) :=
    ⟨U',nativeActualAffineQC_of_pointwiseSplit points⟩
  let η := nativeActualBundleTransportIsoUnit G.independentIso U
  have hη : η.IsCanonicalPullbackUnit :=
    nativeActualBundleTransportIsoUnit_isCanonical81 G.independentIso U
  have tilt' : Tilts R₁.shift (R₁.degree.obj V) :=
    nativeActualTiltsFromKarSourceAtCanonicalUnit81 G.independentIso.hom R₀ R₁
      ⟨U,nativeActualAffineQC_of_pointwiseSplit point⟩ V η hη read unit tilts
  exact {
    DOldActual := D₁
    oldActualCat := inferInstance
    R₀ := R₁
    U := U'
    old := points
    Kar := Classical.choice (oldMarkedChoice_of_namedKarOverWireIso G ρ D hD hρ U j p hs α h₀)
    tilts := tilt' }

#print axioms nativeOriginalOldKarChoiceFromSignedSourceIso81
end HigherReconstruction.D5ActualAffine
end
