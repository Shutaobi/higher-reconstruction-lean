import HigherReconstruction.PaperJoins.Sec081ActualComputedKarProjectionSameWireTarget
import HigherReconstruction.PaperJoins.Sec081DirectPrintedKMCommonGeometryAndPhysicalAt
import HigherReconstruction.PaperJoins.Sec081KarPointwiseFromActualLocalVectorBundleTrivialisation81
import HigherReconstruction.PaperJoins.Sec081KarTiltsFromStandardRegularDerivedCohomology81

/-! On the actual normalized projection computed from the raw linear
KLM lift and the same target-wire equivalence, use the independent
named Kar/CBH basic generator (not a preexisting old End packet).
Its exact geometric bundle, source algebra and free idempotent are
preserved when the full Cartan reads identify its scalar action with the
canonical printed projection. Standard local freeness and actual
regular derived-module Hom reads supply pointwise frames and tilting
using the existing 1391 proofs. No original arc or final geometry
conclusion is part of the named source realization. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Fibre.McKay HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HROriginalKMMarkedP1 Chart HROriginalKMCompletedNoetherianInput
open HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
open HROriginalPublishedIndependentCompleted
open scoped TensorProduct
open HROriginalKMPrincipalRingScheme
open Moment.Transfer.Extending HigherReconstruction.D5ActualAffine.KarMarkedSourceIso81
universe v w v' w' z
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue

/-- The coefficient rebase is on *the same End U*, preserving its
underlying ring equivalence, not a new endomorphism presentation. -/
def actualKarRebaseAlphaFromActualEqualNormalizedCartanReads81
    (a : NativeActualPrintedKMLinearComparison81)
    {P : Type} [Ring P] [Algebra (ActualCBHAffineTraceBase ℂ) P]
    (U : (actualKMPrintedOverWire ℂ).carrier.Modules)
    (α : letI := sourceTraceEnd (actualKMPrintedOverWire ℂ) a.computedNormalizedGeometry.projection U
      P ≃ₐ[ActualCBHAffineTraceBase ℂ] (End U)ᵐᵒᵖ) :
    letI := sourceTraceEnd (actualKMPrintedOverWire ℂ)
      (readNamedParameter (actualKMPrintedOverWire ℂ)) U
    P ≃ₐ[ActualCBHAffineTraceBase ℂ] (End U)ᵐᵒᵖ := by
  let G := actualKMPrintedOverWire ℂ
  let θ := originalKMFullAffineMomentBaseAlgEquiv ℂ
  letI := sourceTraceEnd G a.computedNormalizedGeometry.projection U
  let αr : P ≃+* (End U)ᵐᵒᵖ := α.toRingEquiv
  have αread (t : ActualCBHAffineTraceBase ℂ) :
      αr (algebraMap (ActualCBHAffineTraceBase ℂ) P t) =
      MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U
        (nativeActualContractionGammaHom a.computedNormalizedGeometry.projection t)) :=
    α.commutes t
  have eqRead (t : ActualCBHAffineTraceBase ℂ) :
      nativeActualContractionGammaHom a.computedNormalizedGeometry.projection t =
      nativeActualContractionGammaHom (readNamedParameter G) t := by
    have h₁ := a.computedNormalizedGeometry.normalizedReads (θ t)
    have h₂ := readNamedParameter_gamma G (readNamedParameter G) rfl (θ t)
    change nativeActualContractionGammaHom a.computedNormalizedGeometry.projection (θ.symm (θ t)) = _ at h₁
    change nativeActualContractionGammaHom (readNamedParameter G) (θ.symm (θ t)) = _ at h₂
    rw [θ.symm_apply_apply] at h₁ h₂
    exact h₁.trans h₂.symm
  letI := sourceTraceEnd G (readNamedParameter G) U
  refine { αr with commutes' := ?_ }
  intro t
  change αr (algebraMap (ActualCBHAffineTraceBase ℂ) P t) =
    MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U
      (nativeActualContractionGammaHom (readNamedParameter G) t))
  refine (αread t).trans ?_
  exact congrArg (fun q => MulOpposite.op (nativeActualGlobalEnd_scalarRingHom U q)) (eqRead t)

/-- Exact chosen *named* source-model output of Kar19 Thm3.3/Rmk3.5,
§3.2 and Prop4.15/CBH on the selected normalized simultaneous resolution.
The independent algebra P is characterized by the universal marked
diagram. Local sections of the actual finite locally free U give the
local trivialization read; this is not a target sheaf or old Ext/End
comparison. This type does not assert such a bundle exists for an
arbitrary projection; the normalization above is part of its index. -/
structure NativeKarNamedBasicOnSelectedNormalizedSource81
    (a : NativeActualPrintedKMLinearComparison81)
    (g : a.NormalizedMarkedGeometry) where
  Psrc : Type
  [ring : Ring Psrc]
  [alg : Algebra (ActualCBHAffineTraceBase ℂ) Psrc]
  D : Extended (signedCartan ℂ) Psrc
  univ : Universal D
  U : (actualKMPrintedOverWire ℂ).carrier.Modules
  triv : ∀ x : (actualKMPrintedOverWire ℂ).carrier,
    x ∈ (⊤ : (actualKMPrintedOverWire ℂ).carrier.Opens) →
    ∃ V : (actualKMPrintedOverWire ℂ).carrier.Opens, V ≤ ⊤ ∧ x ∈ V ∧
      ∃ n : ℕ, Nonempty (NativeActualFiniteTrivialisation81 U V n)
  j : nativeStructureModule (actualKMPrintedOverWire ℂ).carrier ⟶ U
  p : U ⟶ nativeStructureModule (actualKMPrintedOverWire ℂ).carrier
  split : j ≫ p = 𝟙 _
  alpha : letI := sourceTraceEnd (actualKMPrintedOverWire ℂ) g.projection U
    Psrc ≃ₐ[ActualCBHAffineTraceBase ℂ] (End U)ᵐᵒᵖ
  marked : MulOpposite.unop (alpha (D.E none)) = p ≫ j

/-- Use only the actual computed normalized source/target record,
whose raw physical wire compatibility is derived, not assumed. -/
abbrev NativeKarNamedBasicOnComputedNormalizedSource81 (a : NativeActualPrintedKMLinearComparison81) :=
  NativeKarNamedBasicOnSelectedNormalizedSource81 a a.computedNormalizedGeometry

namespace NativeKarNamedBasicOnComputedNormalizedSource81
variable {a : NativeActualPrintedKMLinearComparison81}
variable (S : NativeKarNamedBasicOnComputedNormalizedSource81 a)

def point : NativeActualTPointwiseSplit S.U (⊤ : (actualKMPrintedOverWire ℂ).carrier.Opens) :=
  nativeActualPointwiseSplitOfLocallyFreeTrivialisations81 S.triv

def actualQC : NativeActualQCModules (actualKMPrintedOverWire ℂ).carrier :=
  ⟨S.U,nativeActualAffineQC_of_pointwiseSplit S.point⟩

/-- Genuine ordinary derived-category realization of this same U.
All zero and Hom data are the regular-module derived reads from the
actual conservative RHom_Y(U,-), as in the standard tilting theorem.
Tilts of a separate old sheaf and any arc's tilting assertion are not
inputs. The 1391 result constructs Tilts from these reads. -/
structure NamedRegularDerivedRealization where
  D₀ : Type v
  [cat0 : Category.{w} D₀]
  [zero0 : HasZeroMorphisms D₀]
  R₀ : NativeActualSchemeDerivedQCRead81 (actualKMPrintedOverWire ℂ).carrier D₀
  D₁ : Type v'
  [cat1 : Category.{w'} D₁]
  F : R₀.QC ⥤ D₁
  [conservative : F.ReflectsIsomorphisms]
  H : ℤ → D₁ → Type z
  regularRead : ∀ i : ℤ,∀ V : R₀.QC,
    (R₀.degree.obj S.actualQC ⟶ (R₀.shift i).obj V) ≃ H i (F.obj V)
  zeroRead : ∀ V : D₁, (∀ i : ℤ,Subsingleton (H i V)) → IsZero V
  concentrated : ∀ i : ℤ, i≠0 → Subsingleton (H i (F.obj (R₀.degree.obj S.actualQC)))

/-- The exact direct source record is built, not taken as a new
external assumption. At every later use its U is literally S.U. -/
def toPrintedSource (R : NativeKarNamedBasicOnComputedNormalizedSource81.NamedRegularDerivedRealization.{v,w,v',w',z} S) :
    NativeDirectPrintedKMKarRead81.{0,v,w} ℂ := by
  letI := S.ring
  letI := S.alg
  letI := R.cat0
  letI := R.zero0
  letI := R.cat1
  letI := R.conservative
  letI := R.R₀.qcZero
  let α₀ := actualKarRebaseAlphaFromActualEqualNormalizedCartanReads81 a S.U S.alpha
  refine { Psrc := S.Psrc
           ring := S.ring
           alg := S.alg
           D := S.D
           univ := S.univ
           U := S.U
           point := S.point
           j := S.j
           p := S.p
           split := S.split
           alpha := α₀
           marked := ?_
           D₀ := R.D₀
           cat0 := R.cat0
           R₀ := R.R₀
           tilts := ?_ }
  · exact S.marked
  · exact nativeActualTiltsFromRegularDerivedCohomology81 R.R₀.shift
      (R.R₀.degree.obj S.actualQC) R.F R.H R.regularRead R.zeroRead R.concentrated

theorem toPrintedSource_sameU (R : NativeKarNamedBasicOnComputedNormalizedSource81.NamedRegularDerivedRealization.{v,w,v',w',z} S) :
    (S.toPrintedSource R).U=S.U := rfl

end NativeKarNamedBasicOnComputedNormalizedSource81

/-- Only the *remaining* ordinary geometric reads for the already
computed common source. This record intentionally has no source/U or
End presentation field and no theorem 8.1/8.5 conclusion. -/
structure NativeCommonReadsOverFixedPrintedKar81
    (S : NativeDirectPrintedKMKarRead81.{0,v,w} ℂ) where
  Z : NativeActualCommonOldZeroDerivedChoice81 S.old
  oldExt : S.old.OldCechRead81
  H : NativeActualPullbackExistence81.{0}
  L : NativeActualAffinePullbackRead81.{0}
  Awin : NativeActualStacks01SDAffineBaseChange.{0}
  Aframes : NativeActualStacks03DOPullbackFrames81.{0}
  closedPB : NativeClosedScalarPullback81.{0}
  descent : NativePoneCompatibleRankOneDescent81 ℂ
  qcPush : NativeClosedDirectImageAffineQC81.{0}
  tag0316 : AdicCompletionNoetherian0316.{0}
  McKay : NativeActualCommonCentralMcKayRef81 ℂ

def NativeCommonReadsOverFixedPrintedKar81.toCommon
    {S : NativeDirectPrintedKMKarRead81.{0,v,w} ℂ}
    (r : NativeCommonReadsOverFixedPrintedKar81 S) :
    NativeDirectPrintedKMCommonRead81.{0,v,w} (K:=ℂ) :=
  { source := S
    Z := r.Z
    oldExt := r.oldExt
    H := r.H
    L := r.L
    Awin := r.Awin
    Aframes := r.Aframes
    closedPB := r.closedPB
    descent := r.descent
    qcPush := r.qcPush
    tag0316 := r.tag0316
    McKay := r.McKay }

def actualCommonReadFromComputedNormalizedKar81
    {a : NativeActualPrintedKMLinearComparison81}
    (S : NativeKarNamedBasicOnComputedNormalizedSource81 a)
    (R : NativeKarNamedBasicOnComputedNormalizedSource81.NamedRegularDerivedRealization.{v,w,v',w',z} S)
    (r : NativeCommonReadsOverFixedPrintedKar81 (S.toPrintedSource R)) :
    NativeDirectPrintedKMCommonRead81.{0,v,w} (K:=ℂ) :=
  r.toCommon

theorem actualCommonReadFromComputedNormalizedKarSameU81
    {a : NativeActualPrintedKMLinearComparison81}
    (S : NativeKarNamedBasicOnComputedNormalizedSource81 a)
    (R : NativeKarNamedBasicOnComputedNormalizedSource81.NamedRegularDerivedRealization.{v,w,v',w',z} S)
    (r : NativeCommonReadsOverFixedPrintedKar81 (S.toPrintedSource R)) :
    (actualCommonReadFromComputedNormalizedKar81 S R r).source.U=S.U := rfl

#print axioms actualKarRebaseAlphaFromActualEqualNormalizedCartanReads81
#print axioms NativeKarNamedBasicOnComputedNormalizedSource81.toPrintedSource
#print axioms NativeKarNamedBasicOnComputedNormalizedSource81.toPrintedSource_sameU
#print axioms actualCommonReadFromComputedNormalizedKar81
#print axioms actualCommonReadFromComputedNormalizedKarSameU81
end HigherReconstruction.D5ActualAffine
end
