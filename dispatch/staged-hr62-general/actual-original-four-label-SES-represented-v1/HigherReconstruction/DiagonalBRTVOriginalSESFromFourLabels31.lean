import HigherReconstruction.DiagonalBRTVOriginalSESStrictProvenance31
import HigherReconstruction.DiagonalBRTVOriginalPVFromSameSES31
import HigherReconstruction.DiagonalBRTVTableHomLiftTest31

/-! A strict realization of the four literal labels suffices to recover the
unchanged S test, including its given ordinary two classes. No ambient
quasi-full-faithfulness, pretriangulation axiom, or PV inverse enters this
transport. The provenance witness is not produced here. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
open TableHomLift31 (downCycleGrade31 downTest31 downTest_represents31)
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {J : Type} [Fintype J] {w : P k J}

section Single
variable {b : J → P k J} (s : Fibre k R w)
variable (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2) (hb : DiagonalMixed.Splits w b)
variable {S : Singularity k R} (N : OriginalSESSameStrictProvenance31 s h hb S)
local notation "T" => S.model.dg
local notation "Qₖ" => actualOriginalPVKernelCoh31 s h hb
local notation "Q꜀" => s.cokernel (PointRecovery.point hb)
local notation "Qᵣ" => Coh.residue R
local notation "Hₖ" => (T).hom (S.coh.atModule Qₖ) (S.coh.atModule Q꜀)
local notation "Hᵣ" => (T).hom (S.coh.atModule Q꜀) (S.coh.atModule Qᵣ)
local notation "U" => (N.dgMap.pushConePostTarget31 (originalSESFourCone31 s h hb) (originalSESFourConeAug31 s h hb))

def originalSSESFromFourLabels31 :
    (T).Test (S.coh.atModule Qₖ) (S.coh.atModule Q꜀) (S.coh.atModule Qᵣ) :=
  downTest31 U

theorem originalSSESFromFourLabels_represents31 :
    (originalSSESFromFourLabels31 s h hb N).represents :=
  downTest_represents31 _
    (N.dgMap.pushConePostTarget_represents31 (originalSESFourConeSplit31 s h hb)
      (originalSESFourConeAug31 s h hb) (originalSESFourConeAug_invertible31 s h hb))

theorem originalSSESFromFourLabels_f31 :
    Table.degreeZero (originalSSESFromFourLabels31 s h hb N).f =
      S.coh.fromMap (M:=Qₖ) (N:=Q꜀) (actualOriginalPVKernelInclusionR31 s h hb) := by
  change Table.degreeZero (downCycleGrade31 Hₖ 0 (U).f) = _
  rw [Table.StrictConeFunctor31.pushConePostTarget_f31, originalSESFourCone_f31]
  exact N.inclusion_onHZero

theorem originalSSESFromFourLabels_i31 :
    Table.degreeZero (originalSSESFromFourLabels31 s h hb N).i =
      S.coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb) := by
  change Table.degreeZero (downCycleGrade31 Hᵣ 0 (U).i) = _
  rw [Table.StrictConeFunctor31.pushConePostTarget_i31, originalSESFourConeAug_i31]
  exact N.augmentation_onHZero
end Single

variable {I M : Type} [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k} (D : Common E M K m)
variable (s : Fibre k R w)

def OriginalSESFamilyStrictProvenance31 : Prop :=
  ∀ (_ : Parameters k J) (_ : w ≠ 0) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (b : J → P k J) (hb : DiagonalMixed.Splits w b),
    Nonempty (OriginalSESSameStrictProvenance31 s h hb D.comparison.singular)

theorem originalPVSameSESNormalization_of_fourLabels31
    (hF : OriginalSESFamilyStrictProvenance31 D s) :
    OriginalPVSameSESNormalization31 D s := by
  intro p hw h b hb
  obtain ⟨N⟩ := hF p hw h b hb
  refine ⟨originalSSESFromFourLabels31 s h hb N, ?_, ?_,
    originalSSESFromFourLabels_represents31 s h hb N⟩
  · exact (originalSSESFromFourLabels_f31 s h hb N).trans
      (originalProjectionCycle_cls31 D.comparison.singular
        (M:=actualOriginalPVKernelCoh31 s h hb) (N:=s.cokernel (PointRecovery.point hb))
        (actualOriginalPVKernelInclusionR31 s h hb)).symm
  · exact (originalSSESFromFourLabels_i31 s h hb N).trans
      (originalProjectionCycle_cls31 D.comparison.singular
        (M:=s.cokernel (PointRecovery.point hb)) (N:=Coh.residue R)
        (s.comparison h hb)).symm

#print axioms originalSSESFromFourLabels31
#print axioms originalSSESFromFourLabels_represents31
#print axioms originalSSESFromFourLabels_f31
#print axioms originalSSESFromFourLabels_i31
#print axioms originalPVSameSESNormalization_of_fourLabels31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
