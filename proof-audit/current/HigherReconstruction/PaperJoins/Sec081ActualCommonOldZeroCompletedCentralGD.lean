import HigherReconstruction.PaperJoins.Sec081ActualLiteralKMCrepancyNamedDualityReader
import HigherReconstruction.PaperJoins.Sec081CommonActualGDComparisons
import D5ActualWholeCentralOldZeroComparison

/-! The same literal relative KM form is carried to the zero-Cartan
affine resolution and then to its actual completed central scheme. The
two chosen D_QC source models are exactly those already used for the
marked central tilting/generation argument, not new independent models.
The named duality comparisons are applied only at structure objects. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalKMPrincipalRingScheme Moment.Transfer.GeometryMap.Reduction IsLocalRing
open GenericDoubleRoot Singular
universe u v w
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

variable {K : Type u} [Field K] [CharZero K] [IsLocalRing (centralRing K)]
variable (B : NativeCommonOriginalBaseRead81.{u,v,w} K)
variable {c i : K} {hi : i^2 = -1}
variable (S : B.CentralRead c i hi)

def original81OldZeroQC : NativeActualSchemeQCReadForDuality81.{u,v,w}
    (independentOldZeroCartanScheme K) := by
  letI := B.Z.cat
  exact {D := B.Z.D₁, cat := B.Z.cat, read := B.Z.R₁}

def original81CompletedCentralQC : NativeActualSchemeQCReadForDuality81.{u,v,w}
    (publishedCompletedCentralSurface K c i hi) := by
  letI := S.cat
  exact {D := S.D₂, cat := S.cat, read := S.R₂}

abbrev original81ZeroBase := Spec (CommRingCat.of K)
abbrev original81ZeroTarget := Spec (CommRingCat.of (OriginalWireZeroCartanRing K))
abbrev original81ZeroCompleteTarget := Spec (CommRingCat.of (centralRing K))

def original81ZeroDualityG : original81ZeroTarget (K:=K) ⟶ original81ZeroBase (K:=K) :=
  exactSpecMap (originalWireZeroCartanConstant K)

abbrev original81ZeroDualityF : independentOldZeroCartanScheme K ⟶ original81ZeroTarget (K:=K) :=
  independentOldZeroCartanToBase K

def original81ZeroDualityH : independentOldZeroCartanScheme K ⟶ original81ZeroBase (K:=K) :=
  original81ZeroDualityF (K:=K) ≫ original81ZeroDualityG (K:=K)

abbrev original81ZeroDualityQY : original81ZeroCompleteTarget (K:=K) ⟶ original81ZeroTarget (K:=K) :=
  exactSpecMap (originalWireZeroToWholeCentralRing c i hi)

omit [IsLocalRing (centralRing K)] in
theorem original81ZeroDualityCompletionSquare :
    IsPullback (publishedWholeCentralToOldZero K c i hi)
      (publishedCompletedCentralSurface_toCentral K c i hi)
      (original81ZeroDualityF (K:=K)) (original81ZeroDualityQY (c:=c) (i:=i) (hi:=hi)) :=
  publishedWholeCentral_oldZero_isPullback K c i hi

/-- Standard smooth top exterior differential on the actual affine
zero-Cartan resolution, using the canonical base change of the shared
old form. This is an ordinary pullback unit, not a trivialization. -/
structure NativeOriginalKMZeroTopRead81 (O : NativeOriginalKMRationalResidueRead81 K) where
  P : NativeActualQCModules (independentOldZeroCartanScheme K)
  unit : NativeActualRelativeSectionUnit (independentOldZeroCartanToOld K) O.L P.obj
  canonical : unit.IsCanonicalPullbackUnit

def NativeOriginalKMZeroTopRead81.trivial {O : NativeOriginalKMRationalResidueRead81 K}
    (T : NativeOriginalKMZeroTopRead81 O) :
    original81ActualStructureQC (independentOldZeroCartanScheme K) ≅ T.P :=
  (nativeActualAffineQC (independentOldZeroCartanScheme K)).isoMk
    (Classical.choice (nativeOriginalKMRelativeLinePullback81 K O.L (NativeOriginalKMRationalResidueRead81.compatible K O)
      (independentOldZeroCartanToOld K) T.P.obj T.unit T.canonical))

/-- The zero affine ring is the actual zero-Cartan hypersurface and
the completion map the actual maximal ideal completion, with its
coordinate change. Named proper GD, smooth/hypersurface adjunctions
and flat BC only at units, exactly as on the original arc. -/
structure NativeOriginalKMCentralGDRead81 (O : NativeOriginalKMRationalResidueRead81 K)
    (T : NativeOriginalKMZeroTopRead81 O) where
  base : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81ZeroBase (K:=K))
  Y : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81ZeroTarget (K:=K))
  Yc : NativeActualSchemeQCReadForDuality81.{u,v,w} (original81ZeroCompleteTarget (K:=K))
  gAtOS : Y.QC
  hAtOS : (original81OldZeroQC B).QC
  fSharp : NativeActualNamedProperShriekRead81 (original81ZeroDualityF (K:=K)) Y (original81OldZeroQC B)
  fcSharp : NativeActualNamedProperShriekRead81 (publishedCompletedCentralSurface_toCentral K c i hi)
    Yc (original81CompletedCentralQC B S)
  qY : NativeActualNamedFlatPullRead81 (original81ZeroDualityQY (c:=c) (i:=i) (hi:=hi)) Y Yc
  qXDegreeOrdinary : ∀ U : NativeActualQCModules (independentOldZeroCartanScheme K),
    ∃ V : NativeActualQCModules (publishedCompletedCentralSurface K c i hi),
      ∃ η : NativeActualRelativeSectionUnit (publishedWholeCentralToOldZero K c i hi) U.obj V.obj,
        η.IsCanonicalPullbackUnit ∧ Nonempty
          (S.Pcen.pull.obj ((original81OldZeroQC B).read.degree.obj U) ≅
            (original81CompletedCentralQC B S).read.degree.obj V)
  qXStructureRead : S.Pcen.pull.obj (original81OldZeroQC B).O ≅
    (original81CompletedCentralQC B S).O
  SY : Y.QC ≌ Y.QC
  SX : (original81OldZeroQC B).QC ≌ (original81OldZeroQC B).QC
  shiftYRead : SY.functor ≅ Y.read.shift 2
  shiftXRead : SX.functor ≅ (original81OldZeroQC B).read.shift 2
  composition : fSharp.upper.obj gAtOS ≅ hAtOS
  hypersurfaceAdjunction : gAtOS ≅ SY.functor.obj Y.O
  smoothAdjunction : hAtOS ≅ SX.functor.obj ((original81OldZeroQC B).read.degree.obj T.P)
  shiftExact : fSharp.upper.obj (SY.functor.obj Y.O) ≅ SX.functor.obj (fSharp.upper.obj Y.O)
  completionBC : S.Pcen.pull.obj (fSharp.upper.obj Y.O) ≅ fcSharp.upper.obj (qY.pull.obj Y.O)

variable {B S}

/-- The central completion pullback and pushforward are definitionally
the ones already used in native central tilting, with the separately
named flat derived degree-zero ordinary and structure reads. -/
def NativeOriginalKMCentralGDRead81.qX
    {O : NativeOriginalKMRationalResidueRead81 K}
    {T : NativeOriginalKMZeroTopRead81 O}
    (D : NativeOriginalKMCentralGDRead81 B S O T) :
    NativeActualNamedFlatPullRead81 (publishedWholeCentralToOldZero K c i hi)
      (original81OldZeroQC B) (original81CompletedCentralQC B S) where
  pull := S.Pcen.pull
  push := S.Pcen.push
  adj := S.Pcen.adj
  degreeOrdinary := D.qXDegreeOrdinary
  structureRead := D.qXStructureRead

theorem NativeOriginalKMCentralGDRead81.qX_pull
    {O : NativeOriginalKMRationalResidueRead81 K}
    {T : NativeOriginalKMZeroTopRead81 O}
    (D : NativeOriginalKMCentralGDRead81 B S O T) :
    D.qX.pull = S.Pcen.pull := rfl

def NativeOriginalKMCentralGDRead81.completedCrepantIso
    {O : NativeOriginalKMRationalResidueRead81 K}
    {T : NativeOriginalKMZeroTopRead81 O}
    (D : NativeOriginalKMCentralGDRead81 B S O T) :
    D.fcSharp.upper.obj D.Yc.O ≅ (original81CompletedCentralQC B S).O :=
  nativeActualProperShriekStructureFromRelativeAdjunctionAtUnit81
    D.Y.O (original81OldZeroQC B).O ((original81OldZeroQC B).read.degree.obj T.P)
    D.Yc.O (original81CompletedCentralQC B S).O
    D.gAtOS D.hAtOS D.fSharp.upper D.fcSharp.upper
    D.qY.pull D.qX.pull D.SY D.SX D.composition D.hypersurfaceAdjunction
    D.smoothAdjunction D.shiftExact ((original81OldZeroQC B).read.degree.mapIso T.trivial.symm)
    D.completionBC D.qY.structureRead D.qX.structureRead

#print axioms original81OldZeroQC
#print axioms original81CompletedCentralQC
#print axioms original81ZeroDualityCompletionSquare
#print axioms NativeOriginalKMZeroTopRead81.trivial
#print axioms NativeOriginalKMCentralGDRead81.qX_pull
#print axioms NativeOriginalKMCentralGDRead81.completedCrepantIso
end HigherReconstruction.D5ActualAffine
end
