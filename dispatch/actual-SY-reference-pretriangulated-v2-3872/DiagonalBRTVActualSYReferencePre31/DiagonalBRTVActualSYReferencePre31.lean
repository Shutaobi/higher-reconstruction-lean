import HigherReconstruction.DiagonalBRTVNativeWordClosedCones31
import HigherReconstruction.DiagonalBRTVCWOmegaNativeWordCWRoute31
import HigherReconstruction.DiagonalBRTVTableHomLiftPre31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31
import HigherReconstruction.DiagonalBRTVAdmitRoute

/-! Pretriangulatedness of the actual ordinary-universe singular Yoneda
enhancement on the normalized fibre, from the same native Word dg quotient
and exact named finite CW comparison. The lift is reflected on the real
table, not confused with a small original-model dg route. No BRTV ψ,
original marked projection, or old Models naturality is assumed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open PointRecovery.Morita BoundedCoh BoundedQuotient FormalDiagonalHessian
open TableHomLift31 (liftTable pretriangulated_of_liftTable31)
universe u v
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {I : Type v} [Fintype I] [IsLocalRing R] {F : P k I}

theorem actualSY_tablePretriangulated_of_CW31 (s : Fibre k R F)
    (hCW : CW93PublishedFiniteStatement31 k R) :
    (actualSYTable31 k (R:=R)).Pretriangulated := by
  apply pretriangulated_of_liftTable31
  have hw : (nativeWordCWSourceModel31 k R).dg.Pretriangulated :=
    nativeWord_pretriangulated_actual31 k
  have hsy : (nativeWordCWTargetModel31 k R).dg.Pretriangulated :=
    ((nativeWordCWRoute31 k s hCW).pre).mp hw
  exact hsy

theorem actualSY_referencePretriangulated_of_CW31 (s : Fibre k R F)
    (hCW : CW93PublishedFiniteStatement31 k R) :
    (actualSYReferenceSingularity31 k (R:=R)).model.dg.Pretriangulated :=
  actualSY_tablePretriangulated_of_CW31 k s hCW

#print axioms actualSY_tablePretriangulated_of_CW31
#print axioms actualSY_referencePretriangulated_of_CW31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
