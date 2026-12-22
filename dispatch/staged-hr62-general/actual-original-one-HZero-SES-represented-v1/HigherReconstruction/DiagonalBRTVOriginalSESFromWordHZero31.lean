import HigherReconstruction.DiagonalBRTVOriginalNativeWordAlphaHZero31
import HigherReconstruction.DiagonalBRTVOriginalPVFromSameSES31
import HigherReconstruction.DiagonalBRTVTableTestContractedSourceIff31

/-! A genuine ordinary marked quotient comparison on the one actual alpha
suffices for the same S test, without implementing any strictification.
The actual kernel in S has already been contracted independently. The
one-arrow comparison is not inferred from objectwise coker matching. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k} (D : Common E M K m)
variable {J : Type} [Fintype J] {w : P k J} (s : Fibre k R w)

section Fixed
variable {b : J → P k J} (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2) (hb : DiagonalMixed.Splits w b)
local notation "S" => D.comparison.singular
local notation "T" => D.comparison.singular.model.dg
local notation "Q꜀" => s.cokernel (PointRecovery.point hb)
local notation "Qᵣ" => Coh.residue R

theorem actualOriginalPVSESTest_represents_iff_alpha31 (hw : w ≠ 0) :
    (D.actualOriginalPVSESTest31 s h hb hw).represents ↔
      (T).Invertible ((S).coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb)) := by
  obtain ⟨ε,hε⟩ := D.actualOriginalPVKernel_epsilon31 s h hb hw
  let c := D.actualOriginalPVSESTest31 s h hb hw
  have read : Table.degreeZero c.i = (S).coh.fromMap (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb) :=
    (congrArg (fun x => Table.degreeZero x) (D.actualOriginalPVSESTest31_alpha s h hb hw)).trans
      (originalProjectionCycle_cls31 S (M:=Q꜀) (N:=Qᵣ) (s.comparison h hb))
  exact (c.represents_iff_targetInvertible_of_sourceIdentityBoundary31 ε hε).trans
    (iff_of_eq (congrArg (T).Invertible read))

theorem actualOriginalPVSESTest_represents_of_native_HZero_square31
    (N : OriginalSelectedWordAlphaHZeroProvenance31 s h hb S) (hw : w ≠ 0) :
    (D.actualOriginalPVSESTest31 s h hb hw).represents :=
  (D.actualOriginalPVSESTest_represents_iff_alpha31 s h hb hw).mpr
    (actualOldSelectedAlpha_invertible_of_native_square31 s h hb N hw)
end Fixed

def OriginalSESFamilyWordHZeroProvenance31 : Prop :=
  ∀ (_ : Parameters k J) (_ : w ≠ 0) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (b : J → P k J) (hb : DiagonalMixed.Splits w b),
      Nonempty (OriginalSelectedWordAlphaHZeroProvenance31 s h hb D.comparison.singular)

theorem originalPVSameSESNormalization_of_native_HZero_square31
    (H : OriginalSESFamilyWordHZeroProvenance31 D s) : OriginalPVSameSESNormalization31 D s := by
  intro p hw h b hb
  obtain ⟨N⟩ := H p hw h b hb
  exact ⟨D.actualOriginalPVSESTest31 s h hb hw,
    congrArg (fun x => Table.degreeZero x) (D.actualOriginalPVSESTest31_inclusion s h hb hw),
    congrArg (fun x => Table.degreeZero x) (D.actualOriginalPVSESTest31_alpha s h hb hw),
    D.actualOriginalPVSESTest_represents_of_native_HZero_square31 s h hb N hw⟩

#print axioms actualOriginalPVSESTest_represents_iff_alpha31
#print axioms actualOriginalPVSESTest_represents_of_native_HZero_square31
#print axioms originalPVSameSESNormalization_of_native_HZero_square31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
