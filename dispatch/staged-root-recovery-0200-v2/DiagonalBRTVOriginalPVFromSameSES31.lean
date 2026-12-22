import HigherReconstruction.DiagonalBRTVActualSESTargetArrowIso31
import HigherReconstruction.DiagonalBRTVOriginalPVExactSESTest31
import HigherReconstruction.DiagonalBRTVOriginalUniformGammaPVBoundary31

/-! A one-SES local replacement for a global quotient comparison. The
same S must represent its projection of the exact coherent SES as a
Yoneda triangle, with both ordinary arrows read back. The independently
contracted actual kernel then forces the same alpha to be invertible and
yields the fixed-residue eta boundary. It is not assumed to be invertible. -/

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
open CategoryTheory
open D5Contact.Formal.Geometry FormalDiagonalHessian IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K.HExt.Polar BRTV
open PointRecovery PointRecovery.Morita
open HigherReconstruction.Periodic (Cat)
open FiniteQuotient
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
  [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R]
  [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {E : Equation k I R} {K : Cat.Perfect.{0,1} k} {m : Morse k}
  (D : Common E M K m)
set_option maxRecDepth 4700
variable {J : Type} [Fintype J] {w : P k J}
variable (s : Fibre k R w)
local notation "T" => D.comparison.singular.model.dg

def OriginalPVSameSESNormalization31 : Prop :=
  ∀ (_ : Parameters k J) (_ : w ≠ 0) (h : w ∈ IsLocalRing.maximalIdeal (P k J)^2)
    (b : J → P k J) (hb : DiagonalMixed.Splits w b),
    ∃ c : (T).Test
      (D.comparison.singular.coh.atModule (actualOriginalPVKernelCoh31 s h hb))
      (D.comparison.singular.coh.atModule (s.cokernel (point hb)))
      (D.comparison.singular.coh.atModule (Coh.residue R)),
      Table.degreeZero c.f = Table.degreeZero (D.actualOriginalPVKernelInclusionCycle31 s h hb) ∧
      Table.degreeZero c.i = Table.degreeZero (D.actualOriginalPVAlphaCycle31 s h hb) ∧
      c.represents

theorem original_pv_of_actual_same_SES31 (N : OriginalPVSameSESNormalization31 D s) :
    Koszul s D.comparison.singular := by
  intro p hw h b hb
  obtain ⟨c,_,ha,hc⟩ := N p hw h b hb
  obtain ⟨ε,he⟩ := D.actualOriginalPVKernel_epsilon31 s h hb hw
  have hi := c.secondInvertible_of_sourceIdentityBoundary31 hc ε he
  have read := originalProjectionCycle_cls31 D.comparison.singular
    (M:=s.cokernel (point hb)) (N:=Coh.residue R) (s.comparison h hb)
  have ha' : Table.degreeZero c.i =
      D.comparison.singular.coh.fromMap (M:=s.cokernel (point hb)) (N:=Coh.residue R)
        (s.comparison h hb) := ha.trans read
  exact ha' ▸ hi

theorem original_same_residue_eta_boundary_of_actual_same_SES31
    (N : OriginalPVSameSESNormalization31 D s) : OriginalPVBoundaryAtAlpha31 D s :=
  (D.original_pv_iff_actual_gamma_boundary31 s).mp
    (D.original_pv_of_actual_same_SES31 s N)

#print axioms original_pv_of_actual_same_SES31
#print axioms original_same_residue_eta_boundary_of_actual_same_SES31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Common
end
