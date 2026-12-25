import HigherReconstruction.PaperJoins.Sec081NativeOwnUCentralGDInputsForCor85
import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualOriginalSixAffineTensorApplicability
import D5ActualRelativeAffineStacks01I9Applicability
import D5ActualRelativeSectionUnitCanonicalComposite

/-! Only general ringed-space pullback existence and its affine read.
Stacks 0095 and 0096 specify f^* with its universal unit, on arbitrary
original scheme maps and sheaves; 01I9 is the affine tensor comparison
for a finite locally free source, on actual affine inverse windows.
The proof packages the same one chosen unit, not independent comparisons
of its endomorphism algebra or a result about a particular D5 base. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

structure NativeActualChosenPullback81 {X Y : Scheme.{u}}
    (g : Y ⟶ X) (A : X.Modules) where
  target : Y.Modules
  η : NativeActualRelativeSectionUnit g A target
  canonical : η.IsCanonicalPullbackUnit

def NativeActualPullbackExistence81 : Prop :=
  ∀ (X Y : Scheme.{u}) (g : Y ⟶ X) (A : X.Modules),
    Nonempty (NativeActualChosenPullback81 g A)

def NativeActualAffinePullbackRead81 : Prop :=
  ∀ (X Y : Scheme.{u}) (g : Y ⟶ X) (A : X.Modules) (B : Y.Modules)
    (η : NativeActualRelativeSectionUnit g A B),
    η.IsCanonicalPullbackUnit →
    NativeActualTPointwiseSplit A (⊤ : X.Opens) →
    η.AffineLocalTensorInput

def nativeActualChoosePullback81 (H : NativeActualPullbackExistence81.{u})
    {X Y : Scheme.{u}} (g : Y ⟶ X) (A : X.Modules) :
    NativeActualChosenPullback81 g A :=
  Classical.choice (H X Y g A)

theorem nativeActualHasSpecOfPresentation81 {X : Scheme.{u}} {W : X.Opens}
    (p : NativeActualSpecOpenPresentation W) : NativeActualHasSpec W := by
  letI : IsOpenImmersion p.incl := p.isOpen
  exact ⟨p.A, ⟨IsOpenImmersion.isoOfRangeEq p.incl W.ι
    (p.range.trans (Scheme.Opens.range_ι W).symm)⟩⟩

def nativeActualStacks01I9OfAffineRead81 {X Y : Scheme.{u}} {g : Y ⟶ X}
    {A : X.Modules} {B : Y.Modules} (η : NativeActualRelativeSectionUnit g A B)
    (aff : η.AffineLocalTensorInput) :
    NativeActualStacks01I9ForChosenUnit η where
  chartComparison W hW hZ :=
    η.chartPullback W (aff W (nativeActualHasSpecOfPresentation81 hW)
      (nativeActualHasSpecOfPresentation81 hZ))
  reads W hW hZ x :=
    η.chartPullback_reads_unit W (aff W (nativeActualHasSpecOfPresentation81 hW)
      (nativeActualHasSpecOfPresentation81 hZ)) x

/- Pull back directly along the actual composite into the published model,
then transport that SAME target back along the fixed original iso. -/
private theorem nativePullbackIsoCancel81 {X Y Z : Scheme.{u}}
    (ε : Z ≅ Y) (g : Z ⟶ X) : ε.hom ≫ (ε.inv ≫ g) = g := by
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Fix the entire dependent family before substituting in the map. -/
private def nativeActualTransportUnit81 {X Z : Scheme.{u}}
    {g g' : Z ⟶ X} {A : X.Modules} {B : Z.Modules}
    (e : g = g') (η : NativeActualRelativeSectionUnit g A B) :
    NativeActualRelativeSectionUnit g' A B :=
  e ▸ η

def NativeActualChosenPullback81.toNativeViaIso {X Y Z : Scheme.{u}}
    {A : X.Modules} (ε : Z ≅ Y) (g : Z ⟶ X)
    (p : NativeActualChosenPullback81 (ε.inv ≫ g) A) :
    NativeActualRelativeSectionUnit g A
      ((nativeActualBundleTransportAlongIso ε).obj p.target) :=
  nativeActualTransportUnit81 (nativePullbackIsoCancel81 ε g)
    (p.η.alongComposite (nativeActualBundleTransportIsoUnit ε p.target))

theorem NativeActualChosenPullback81.toNativeViaIso_isCanonical
    {X Y Z : Scheme.{u}} {A : X.Modules} (ε : Z ≅ Y) (g : Z ⟶ X)
    (p : NativeActualChosenPullback81 (ε.inv ≫ g) A) :
    (p.toNativeViaIso ε g).IsCanonicalPullbackUnit := by
  unfold NativeActualChosenPullback81.toNativeViaIso nativeActualTransportUnit81
  exact NativeActualRelativeSectionUnit.transport_isCanonicalPullbackUnit
    (nativePullbackIsoCancel81 ε g)
    (p.η.alongComposite (nativeActualBundleTransportIsoUnit ε p.target))
    (p.η.alongComposite_isCanonicalPullbackUnit
      (nativeActualBundleTransportIsoUnit ε p.target) p.canonical
      (nativeActualBundleTransportIsoUnit_isCanonical81 ε p.target))

#print axioms nativeActualChoosePullback81
#print axioms nativeActualHasSpecOfPresentation81
#print axioms nativeActualStacks01I9OfAffineRead81
#print axioms NativeActualChosenPullback81.toNativeViaIso_isCanonical
end HigherReconstruction.D5ActualAffine
end
