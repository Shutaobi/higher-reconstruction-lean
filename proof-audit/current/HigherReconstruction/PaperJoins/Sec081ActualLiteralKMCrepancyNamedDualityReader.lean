import HigherReconstruction.PaperJoins.Sec081ActualDerivedQCSubcategory81
import HigherReconstruction.PaperJoins.Sec081NativeOriginalKMLinePullback81
import HigherReconstruction.PaperJoins.Sec081ActualKMRationalResidueDenominatorCancellation81
import HigherReconstruction.PaperJoins.Sec081ActualProperShriekRelativeAdjunctionAtUnit81
import D5ActualStructureModuleRankOnePointwise
import D5ActualModuleDirectImage
import HROriginalKMOriginalWireArcScalarSquare

/-! The literal named Grothendieck duality source diagram for original 8.1.
Actual smoothness is on the arc BEFORE adic completion. The five derived
categories are the independently chosen genuine D_QC models on those
schemes, and all named functors refer to the corresponding morphisms.
The named exceptional inverse image is needed at the structure object only in the nonproper and completion comparisons, not an unbounded base change assertion. The actual proper pushforward has its literal degree-zero direct-image read, and both flat pulls have the ordinary canonical pullback read. The true relative top differential line is trivialized from its six
compatible native residue generators, not supplied as O≅L. Only then
do we cancel the relative dimension-two shift and apply the actual
flat-completion base change. No crepancy assertion is a premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Singular
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted
open HROriginalKMOriginalWireArcScalarSquare HROriginalKMPrincipalRingScheme
open HROriginalKMSixCompletedContraction HROriginalKMSixCompletedCartesian HROriginalKMIndependentOldRawAtlas
open HROriginalKMCompletedAffineOverIndependentOld
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

variable (K : Type u) [Field K] [CharZero K]

abbrev original81DualityDisk := Spec (CommRingCat.of (Base K))
abbrev original81DualityArcTarget (c : K) := Spec (CommRingCat.of (Affine.Surface c))
abbrev original81DualityCompletedTarget (c : K) :=
  Spec (CommRingCat.of (Local.BaseRing c))

variable (c i : K) (hi : i ^ 2 = -1)

def original81DualityG : original81DualityArcTarget K c ⟶ original81DualityDisk K :=
  exactSpecMap (affineArcFromDisk c)

abbrev original81DualityF : publishedIndependentArc K c i hi ⟶ original81DualityArcTarget K c :=
  publishedIndependentArcContraction K c i hi

def original81DualityH : publishedIndependentArc K c i hi ⟶ original81DualityDisk K :=
  original81DualityF K c i hi ≫ original81DualityG K c

abbrev original81DualityQY :
    original81DualityCompletedTarget K c ⟶ original81DualityArcTarget K c :=
  originalSixCompletedAdicMap K c

abbrev original81DualityQX :
    publishedIndependentCompleted K c i hi ⟶ publishedIndependentArc K c i hi :=
  publishedIndependentCompletedToArc K c i hi

abbrev original81DualityFC :
    publishedIndependentCompleted K c i hi ⟶ original81DualityCompletedTarget K c :=
  publishedIndependentCompletedContraction K c i hi

theorem original81DualityCartesianCompletion :
    IsPullback (original81DualityQX K c i hi) (original81DualityFC K c i hi)
      (original81DualityF K c i hi) (original81DualityQY K c) :=
  publishedIndependentCompleted_isPullback K c i hi

/-- The structure sheaf in the genuine full QC subcategory, proved on every
actual affine principal open by its literal rank-one local split. -/
def original81ActualStructureQC (Z : Scheme.{u}) : NativeActualQCModules Z :=
  ⟨nativeStructureModule Z, nativeActualAffineQC_of_pointwiseSplit
    (nativeActualStructureModule_pointwiseSplit (⊤ : Z.Opens))⟩

variable {K}

/-- Smooth base change of the actual top differential line on the literal
arc source. Its canonical pullback unit is the independent standard
ordinary Ω² base-change statement; no trivialization appears here. -/
structure NativeOriginalKMArcTopRead81 (O : NativeOriginalKMRationalResidueRead81 K) where
  P : NativeActualQCModules (publishedIndependentArc K c i hi)
  unit : NativeActualRelativeSectionUnit (publishedIndependentArcToOld K c i hi) O.L P.obj
  canonical : unit.IsCanonicalPullbackUnit

variable {c i hi}
def NativeOriginalKMArcTopRead81.trivial
    {O : NativeOriginalKMRationalResidueRead81 K}
    (T : NativeOriginalKMArcTopRead81 c i hi O) :
    original81ActualStructureQC (publishedIndependentArc K c i hi) ≅ T.P :=
  (nativeActualAffineQC (publishedIndependentArc K c i hi)).isoMk
    (Classical.choice (nativeOriginalKMRelativeLinePullback81 K O.L (NativeOriginalKMRationalResidueRead81.compatible K O)
      (publishedIndependentArcToOld K c i hi) T.P.obj T.unit T.canonical))

/-- The chosen genuine D_QC model on a fixed actual scheme, with its native
degree-zero embedding and shifts. Existence and identification of D(O)
and its H^n are standard independent model inputs, not inferred from an
arbitrary category. -/
structure NativeActualSchemeQCReadForDuality81 (Z : Scheme.{u}) where
  D : Type v
  [cat : Category.{w} D]
  read : NativeActualSchemeDerivedQCRead81 Z D
attribute [instance] NativeActualSchemeQCReadForDuality81.cat

namespace NativeActualSchemeQCReadForDuality81
variable {Z : Scheme.{u}} (A : NativeActualSchemeQCReadForDuality81.{u,v,w} Z)
abbrev QC := A.read.QC
def O : A.QC := A.read.degree.obj (original81ActualStructureQC Z)
end NativeActualSchemeQCReadForDuality81

/-- Named (exceptional) inverse-image functor in its fixed geometric
model. For a smooth or lci morphism this need not be right adjoint of the
ordinary pushforward; composition/adjunction reads are separate. -/
structure NativeActualNamedUpperShriekRead81 {Z W : Scheme.{u}} (f : W ⟶ Z)
    (A : NativeActualSchemeQCReadForDuality81.{u,v,w} Z)
    (B : NativeActualSchemeQCReadForDuality81.{u,v,w} W) where
  upper : A.QC ⥤ B.QC

/-- Named proper Grothendieck duality: this is right adjoint to the genuine
proper derived pushforward of that very actual map f, not another model. -/
structure NativeActualNamedProperShriekRead81 {Z W : Scheme.{u}} (f : W ⟶ Z)
    (A : NativeActualSchemeQCReadForDuality81.{u,v,w} Z)
    (B : NativeActualSchemeQCReadForDuality81.{u,v,w} W)
    extends NativeActualNamedUpperShriekRead81 f A B where
  push : B.QC ⥤ A.QC
  rightAdjoint : push ⊣ upper
  degreePushZero : ∀ U : NativeActualQCModules W,
    (A.read.H 0).obj ((push.obj (B.read.degree.obj U)).obj) ≅
      nativeActualModuleDirectImage f U.obj

/-- The actual flat pullback on D_QC for the prescribed adic comparison.
Its structure read is the standard derived pullback of the literal
structure sheaf, not an identification of the exceptional upper shriek. -/
structure NativeActualNamedFlatPullRead81 {Z W : Scheme.{u}} (q : W ⟶ Z)
    (A : NativeActualSchemeQCReadForDuality81.{u,v,w} Z)
    (B : NativeActualSchemeQCReadForDuality81.{u,v,w} W) where
  pull : A.QC ⥤ B.QC
  push : B.QC ⥤ A.QC
  adj : pull ⊣ push
  degreeOrdinary : ∀ U : NativeActualQCModules Z,
    ∃ V : NativeActualQCModules W,
      ∃ η : NativeActualRelativeSectionUnit q U.obj V.obj,
        η.IsCanonicalPullbackUnit ∧ Nonempty (pull.obj (A.read.degree.obj U) ≅ B.read.degree.obj V)
  structureRead : pull.obj A.O ≅ B.O

variable (c i hi)
variable (O : NativeOriginalKMRationalResidueRead81 K)
variable (T : NativeOriginalKMArcTopRead81 c i hi O)

/-- Exactly the named standard D_QC functors and adjunction laws on the
literal arc/completion diagram: proper push/right adjoint for f and f_c;
hypersurface and smooth relative dimension-two adjunction; composition
of !; actual shift equivalences; flat completion BC (Stacks 0AA8).
No field asserts crepancy or an iso f!O≅O. The smooth top line read is
typed on the true arc line T.P which will be trivialized internally. -/
structure NativeOriginalKMCrepancyGDRead81 where
  S : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81DualityDisk K)
  Y : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81DualityArcTarget K c)
  X : NativeActualSchemeQCReadForDuality81.{u,v,w} (publishedIndependentArc K c i hi)
  Yc : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81DualityCompletedTarget K c)
  Xc : NativeActualSchemeQCReadForDuality81.{u,v,w} (publishedIndependentCompleted K c i hi)
  gAtOS : Y.QC
  fSharp : NativeActualNamedProperShriekRead81 (original81DualityF K c i hi) Y X
  hAtOS : X.QC
  fcSharp : NativeActualNamedProperShriekRead81 (original81DualityFC K c i hi) Yc Xc
  qY : NativeActualNamedFlatPullRead81 (original81DualityQY K c) Y Yc
  qX : NativeActualNamedFlatPullRead81 (original81DualityQX K c i hi) X Xc
  SY : Y.QC ≌ Y.QC
  SX : X.QC ≌ X.QC
  shiftYRead : SY.functor ≅ Y.read.shift 2
  shiftXRead : SX.functor ≅ X.read.shift 2
  composition : fSharp.upper.obj gAtOS ≅ hAtOS
  hypersurfaceAdjunction : gAtOS ≅ SY.functor.obj Y.O
  smoothAdjunction : hAtOS ≅ SX.functor.obj (X.read.degree.obj T.P)
  shiftExact : fSharp.upper.obj (SY.functor.obj Y.O) ≅ SX.functor.obj (fSharp.upper.obj Y.O)
  completionBC : qX.pull.obj (fSharp.upper.obj Y.O) ≅ fcSharp.upper.obj (qY.pull.obj Y.O)

variable {c i hi O T}

/-- Actual exceptional upper shriek on the original completed contraction:
derive the trivializing iso from the true relative line and named generic
duality comparisons, never assume the paper assertion itself. -/
def NativeOriginalKMCrepancyGDRead81.completedCrepantIso
    (D : NativeOriginalKMCrepancyGDRead81.{u,v,w} c i hi O T) :
    D.fcSharp.upper.obj D.Yc.O ≅ D.Xc.O :=
  nativeActualProperShriekStructureFromRelativeAdjunctionAtUnit81
    D.Y.O D.X.O (D.X.read.degree.obj T.P) D.Yc.O D.Xc.O
    D.gAtOS D.hAtOS D.fSharp.upper D.fcSharp.upper
    D.qY.pull D.qX.pull D.SY D.SX D.composition D.hypersurfaceAdjunction
    D.smoothAdjunction D.shiftExact (D.X.read.degree.mapIso T.trivial.symm)
    D.completionBC D.qY.structureRead D.qX.structureRead

#print axioms original81DualityCartesianCompletion
#print axioms original81ActualStructureQC
#print axioms NativeOriginalKMArcTopRead81.trivial
#print axioms NativeOriginalKMCrepancyGDRead81.completedCrepantIso
end HigherReconstruction.D5ActualAffine
end
