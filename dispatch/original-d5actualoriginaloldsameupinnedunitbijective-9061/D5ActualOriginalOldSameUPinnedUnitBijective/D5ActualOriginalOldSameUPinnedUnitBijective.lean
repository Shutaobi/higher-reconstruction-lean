import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualBundleTransportRoundtripSections

/-! The actual canonical old unit is bijective on every old open, not
just the six charts. Its two unit components are the checked inverse-
open maps on the originally supplied U and its actual transport. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

private theorem nativeActualSectionUnit_bijective_transport
    {X Y : Scheme.{u}} {g h : Y ⟶ X} (eq : g = h) {U : X.Modules} {V : Y.Modules}
    (η : NativeActualRelativeSectionUnit g U V) (W : X.Opens)
    (hb : Function.Bijective (fun x : chartSections W U => η.nat.app (op W) x)) :
    Function.Bijective (fun x : chartSections W U =>
      ((eq ▸ η) : NativeActualRelativeSectionUnit h U V).nat.app (op W) x) := by
  cases eq
  exact hb

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5IndependentOldActualGraph_pinnedChosenUnit_bijective
    (U : (independentOldRawScheme K).Modules) (W : (independentOldRawScheme K).Opens) :
    Function.Bijective (fun x : chartSections W U =>
      (nativeD5IndependentOldActualGraph_pinnedChosenUnit K U).nat.app (op W) x) := by
  let G := nativeD5IndependentOldActualGraphInput K
  let e := nativeToIndependentOldRawIso K
  let h := G.independentIso
  let V := G.independentChosenBundle U
  let eta := nativeActualBundleTransportIsoUnit h U
  let theta := nativeActualBundleTransportIsoUnit e V
  let W' := h.hom ⁻¹ᵁ W
  have h₁ : Function.Bijective (fun x : chartSections W U => eta.nat.app (op W) x) :=
    nativeActualBundleTransportRoundtripArrow_bijective h U W
  have h₂ : Function.Bijective (fun x : chartSections W' V => theta.nat.app (op W') x) :=
    nativeActualBundleTransportRoundtripArrow_bijective e V W'
  have hh : Function.Bijective (fun x : chartSections W U =>
      (G.nativeChosenUnit U).nat.app (op W) x) := by
    change Function.Bijective (fun x : chartSections W U =>
      theta.nat.app (op W') (eta.nat.app (op W) x))
    exact h₂.comp h₁
  exact nativeActualSectionUnit_bijective_transport
    (nativeD5IndependentOldActualGraph_chosenComposite K) (G.nativeChosenUnit U) W hh

#print axioms nativeD5IndependentOldActualGraph_pinnedChosenUnit_bijective
end HigherReconstruction.D5ActualAffine
end
