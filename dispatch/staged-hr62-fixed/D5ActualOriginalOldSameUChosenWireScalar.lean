import D5ActualNamedOldClosureSameChosenModule
import D5ActualBundleTransportEndContractionScalar
import HROriginalKMIndependentOldRawIsoOverWire

/-! The actual two-leg old-to-native End comparison preserves
the literal Wire scalars. The independent leg is not removed by a
definitional identification of the two transported module objects. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget
open HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance namedOldChosenWireRing : CommRing (HROriginalWireBase.Surface K) :=
  Ideal.Quotient.commRing (HROriginalWireBase.EquationIdeal K)

theorem nativeD5OriginalOldSameUChosenEndEquiv_wire
    (U : (independentOldRawScheme K).Modules) (r : HROriginalWireBase.Surface K) :
    (nativeD5IndependentOldActualGraphInput K).nativeChosenEndEquiv U
        (nativeActualGlobalEnd_scalarRingHom U
          (nativeActualContractionGammaHom (independentOldRawWireProjection K) r)) =
      nativeActualGlobalEnd_scalarRingHom
        (NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U)
        (nativeActualContractionGammaHom (originalSixWireProjection K) r) := by
  let G := nativeD5IndependentOldActualGraphInput K
  let e₁ : independentOldRawScheme K ≅ independentOldRawScheme K := G.independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let π := independentOldRawWireProjection K
  let ρ := originalSixWireProjection K
  let U₁ : (independentOldRawScheme K).Modules := G.independentChosenBundle U
  have square₁ : e₁.inv ≫ π = π := by
    calc
      _ = e₁.inv ≫ (e₁.hom ≫ π) :=
        congrArg (fun f => e₁.inv ≫ f) G.independentIso_wire.symm
      _ = _ := Iso.inv_hom_id_assoc e₁ π
  have square₂ : e₂.inv ≫ ρ = π := by
    calc
      _ = e₂.inv ≫ (e₂.hom ≫ π) :=
        congrArg (fun f => e₂.inv ≫ f) (nativeToIndependentOldRawIso_over_wire K).symm
      _ = _ := Iso.inv_hom_id_assoc e₂ π
  have read₁ :
      nativeActualTransportEndEquiv e₁ U
        (nativeActualGlobalEnd_scalarRingHom U (nativeActualContractionGammaHom π r)) =
      nativeActualGlobalEnd_scalarRingHom U₁ (nativeActualContractionGammaHom π r) :=
    nativeActualTransportEndEquiv_contractionScalar e₁ U π π square₁ r
  have read₂ :=
    nativeActualTransportEndEquiv_contractionScalar e₂ U₁ ρ π square₂ r
  exact (congrArg (fun f : End U₁ => nativeActualTransportEndEquiv e₂ U₁ f) read₁).trans read₂

#print axioms nativeD5OriginalOldSameUChosenEndEquiv_wire
end HigherReconstruction.D5ActualAffine
end
