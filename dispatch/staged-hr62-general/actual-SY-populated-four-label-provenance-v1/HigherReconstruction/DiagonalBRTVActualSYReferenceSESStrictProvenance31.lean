import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVActualFullSYSES31
import HigherReconstruction.DiagonalBRTVOriginalSESStrictProvenance31

/-! The honest four-label provenance can be populated in the constructed
canonical full SY reference, using the actual strict evaluation and the
actual literal coherent maps. This does not populate it in the separately
chosen old S or identify their projections. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open FiniteQuotient
open BoundedCoh BoundedQuotient SYStalk.StalkBounded SYStalk.OmegaCup31
open TableHomLift31 (downCycleGrade31 liftTable)
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
local notation "Kₚ" => nativePerfectK31 R
local notation "T" => actualSYTable31 k (R:=R)
local notation "G" => actualSYWordNativeFirstLiftStrict31 k (R:=R)
local notation "S" => actualSYReferenceSingularity31 k (R:=R)

theorem actualSYReferenceClosed_from_native_stalk31 {A B : Coh R} (f : A.M →ₗ[R] B.M) :
    downCycleGrade31 ((T).hom (object A) (object B)) 0
      ((G).mapClosedZero31 (nativeWordChainCycle31 k Kₚ (SYStalk.StalkComplex.morphism (M:=A) (N:=B) f))) =
        actualSYCoherentCycle31 k f := by
  apply Subtype.ext
  exact (congrArg ULift.down (actualSYWordNativeFirstLift_chain_val31
    (SYStalk.StalkComplex.morphism (M:=A) (N:=B) f))).trans (actualSYCoherentCycle_val31 k f).symm

variable [IsLocalRing R] {J : Type} [Fintype J] {w : P k J} {b : J → P k J}
variable (s : Fibre k R w) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
variable (hb : DiagonalMixed.Splits w b)
local notation "Kα" => actualOriginalPVKernelCoh31 s h hb
local notation "Cα" => s.cokernel (PointRecovery.point hb)
local notation "Rα" => Coh.residue R

private def actualSYReferenceFourLabelStrict31 :
    Table.StrictConeFunctor31 (originalSESNativeFourTable31 s h hb) (liftTable (S).model.dg)
      (originalSESTargetLabels31 s h hb S (chainCone31 (actualNativeSESInclusion31 s h hb))) where
  map A B := (G).map (originalSESSourceLabels31 s h hb A) (originalSESSourceLabels31 s h hb B)
  unit A := (G).unit (originalSESSourceLabels31 s h hb A)
  comp := by
    intro A B C p q n e x y
    exact (G).comp (a:=originalSESSourceLabels31 s h hb A) (b:=originalSESSourceLabels31 s h hb B)
      (c:=originalSESSourceLabels31 s h hb C) e x y

def actualSYReferenceSESStrictProvenance31 : OriginalSESSameStrictProvenance31 s h hb S where
  coneLabel := chainCone31 (actualNativeSESInclusion31 s h hb)
  dgMap := actualSYReferenceFourLabelStrict31 s h hb
  inclusion_onHZero :=
    congrArg (fun x : (T).ZMap (object Kα) (object Cα) 0 => Table.degreeZero x)
      (actualSYReferenceClosed_from_native_stalk31 (A:=Kα) (B:=Cα)
        (actualOriginalPVKernelInclusionR31 s h hb))
  augmentation_onHZero :=
    congrArg (fun x : (T).ZMap (object Cα) (object Rα) 0 => Table.degreeZero x)
      (actualSYReferenceClosed_from_native_stalk31 (A:=Cα) (B:=Rα) (s.comparison h hb))

#print axioms actualSYReferenceClosed_from_native_stalk31
#print axioms actualSYReferenceFourLabelStrict31
#print axioms actualSYReferenceSESStrictProvenance31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
