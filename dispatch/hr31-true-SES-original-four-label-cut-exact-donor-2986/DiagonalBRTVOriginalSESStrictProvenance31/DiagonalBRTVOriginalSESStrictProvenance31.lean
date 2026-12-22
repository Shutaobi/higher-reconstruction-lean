import HigherReconstruction.DiagonalBRTVActualNativeWordSES31
import HigherReconstruction.DiagonalBRTVStrictConePostTarget31
import HigherReconstruction.DiagonalBRTVTableHomLiftGrade31
import HigherReconstruction.DiagonalEnhancementFull

/-! Exact sufficient provenance for implementing the published ordinary
quotient on the four labels of this *particular* short exact sequence in
the already chosen S. It is stronger than objectwise dg equivalence or the
existence of some cone. Neither representability nor the alpha inverse is
a field. A strict lift of a published quasi-functor on these literal data
is not supplied by the quoted comparison theorem alone. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded
open TableHomLift31 (liftTable downCycleGrade31)
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kₚ" => nativePerfectK31 R
local notation "Qₖ" => actualOriginalPVKernelCoh31 s h hb
local notation "Q꜀" => s.cokernel (PointRecovery.point hb)
local notation "Qᵣ" => Coh.residue R
local notation "Inc" => actualNativeSESInclusion31 s h hb
local notation "Aug" => actualNativeSESProjection31 s h hb

inductive ActualSESMark31
  | kernel
  | coker
  | cone
  | residue

def originalSESSourceLabels31 : ActualSESMark31 → BoundedCoh R
  | .kernel => object Qₖ
  | .coker => object Q꜀
  | .cone => chainCone31 Inc
  | .residue => object Qᵣ

def originalSESTargetLabels31 (S : Singularity k R) (W : S.model.Obj) :
    ActualSESMark31 → S.model.Obj
  | .kernel => S.coh.atModule Qₖ
  | .coker => S.coh.atModule Q꜀
  | .cone => W
  | .residue => S.coh.atModule Qᵣ

abbrev originalSESNativeFourTable31 :=
  (nativeWordTable31 k Kₚ).full (originalSESSourceLabels31 s h hb)
local notation "L₄" => originalSESNativeFourTable31 s h hb

def originalSESFourKernelCycle31 : (L₄).ZMap .kernel .coker 0 :=
  nativeWordChainCycle31 k Kₚ Inc

def originalSESFourAlphaCycle31 : (L₄).ZMap .coker .residue 0 :=
  nativeWordChainCycle31 k Kₚ (SYStalk.SelectedFirstLocalization.selectedArrow s h hb)

def originalSESFourConeAug31 : (L₄).ZMap .cone .residue 0 :=
  nativeWordChainCycle31 k Kₚ Aug

def originalSESFourCone31 : (L₄).Test .kernel .coker .cone :=
  let c := nativeWordRawChainConeTest31 k Kₚ Inc
  ⟨c.f, c.i, c.h, c.dh⟩

def originalSESFourConeSplit31 : Table.SplitConeMatrix31 (originalSESFourCone31 s h hb) :=
  let f := ofChain (A:=object Qₖ) (B:=object Q꜀) Inc
  let d := (nativeBoundedZeroIngress31 k Kₚ).pushSplit (nativeBoundedZeroConeSplit31 k Kₚ f.val f.property)
  ⟨d.p,d.q,d.pi,d.pj,d.qi,d.qj,d.split⟩

theorem originalSESFourConeAug_invertible31 :
    (L₄).Invertible (Table.degreeZero (originalSESFourConeAug31 s h hb)) :=
  nativeWordChainCycle_invertible_of_quasi31 k Aug (actualNativeSESProjection_quasi31 s h hb)

theorem originalSESFourCone_f31 :
    (originalSESFourCone31 s h hb).f = originalSESFourKernelCycle31 s h hb :=
  nativeWordRawChainConeTest_f31 k Kₚ Inc

theorem originalSESFourConeAug_i31 :
    ((originalSESFourCone31 s h hb).postTarget31 (originalSESFourConeAug31 s h hb)).i =
      originalSESFourAlphaCycle31 s h hb :=
  actualNativeWordSES_alpha31 s h hb

structure OriginalSESSameStrictProvenance31 (S : Singularity k R) where
  coneLabel : S.model.Obj
  dgMap : Table.StrictConeFunctor31 (L₄) (liftTable S.model.dg)
    (originalSESTargetLabels31 s h hb S coneLabel)
  inclusion_onHZero :
    Table.degreeZero (downCycleGrade31
      (S.model.dg.hom (S.coh.atModule Qₖ) (S.coh.atModule Q꜀)) 0
      (dgMap.mapClosedZero31 (originalSESFourKernelCycle31 s h hb))) =
      S.coh.fromMap (M:=Qₖ) (N:=Q꜀) (actualOriginalPVKernelInclusionR31 s h hb)
  augmentation_onHZero :
    Table.degreeZero (downCycleGrade31
      (S.model.dg.hom (S.coh.atModule Q꜀) (S.coh.atModule Qᵣ)) 0
      (dgMap.mapClosedZero31 (originalSESFourAlphaCycle31 s h hb))) =
      S.coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb)

#print axioms originalSESSourceLabels31
#print axioms originalSESTargetLabels31
#print axioms originalSESFourConeSplit31
#print axioms originalSESFourConeAug_invertible31
#print axioms originalSESFourCone_f31
#print axioms originalSESFourConeAug_i31
#print axioms OriginalSESSameStrictProvenance31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
