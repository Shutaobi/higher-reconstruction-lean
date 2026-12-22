import HigherReconstruction.DiagonalBRTVLiteralEntryCokEvenCover31
import HigherReconstruction.HHPeriodTakahashi

/-! The representation of the original literal MF labels uses
exactly their Coker R-modules, scalar restriction along k→R,
and the original even-part basis covers. This does not supply a
Periodic dg enhancement, a StableEnd identification, the Takahashi
classification, or a distinguished residue module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open MvPowerSeries FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F)
set_option maxRecDepth 4300

def actualLiteralEntryCokerRep31 :
    HigherReconstruction.Periodic.Cat.Rep k R (Z2.Label F) where
  T Q := (s.entryCok Q.down).M
  add Q := (s.entryCok Q.down).group
  mod Q := (s.entryCok Q.down).mod
  vec Q := Module.compHom (s.entryCok Q.down).M (algebraMap k R)
  tower Q := by
    letI : Module k (s.entryCok Q.down).M :=
      Module.compHom (s.entryCok Q.down).M (algebraMap k R)
    refine ⟨fun a r x => ?_⟩
    change (a • r) • x = (algebraMap k R a) • (r • x)
    rw [Algebra.smul_def, mul_smul]
  finite Q := (s.entryCok Q.down).finite
  freeCover Q := actualLiteralEntryCokEvenCover31 s Q.down

theorem actualLiteralEntryCokerRep_module31 (Q : Z2.Label F) :
    (actualLiteralEntryCokerRep31 s).T Q = (s.entryCok Q.down).M := rfl

theorem actualLiteralEntryCokerRep_cover31 (Q : Z2.Label F) :
    (actualLiteralEntryCokerRep31 s).freeCover Q =
      actualLiteralEntryCokEvenCover31 s Q.down := rfl

#print axioms actualLiteralEntryCokerRep31
#print axioms actualLiteralEntryCokerRep_module31
#print axioms actualLiteralEntryCokerRep_cover31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
