import HigherReconstruction.DiagonalBRTVFiniteMFLiteralFraming31

/-! Identity and composition on the actual closed literal frames. -/

noncomputable section
open scoped Classical
namespace HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF

open FormalDiagonalHessian
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {Q T V : FiniteMF (P k I) F}
set_option maxRecDepth 4000

theorem framedPowerSeriesRow_id31 (Q : FiniteMF (P k I) F) :
    framedPowerSeriesRow31 (Q:=Q) (T:=Q) LinearMap.id LinearMap.id =
      (Z2.literal (algebraMap k (P k I)) F).dg.id (framedPowerSeriesLabel31 Q) := by
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I))
    (framedPowerSeriesRow31 (Q:=Q) (T:=Q) LinearMap.id LinearMap.id) =
    Z2.raw (algebraMap k (P k I))
      ((Z2.literal (algebraMap k (P k I)) F).dg.id (framedPowerSeriesLabel31 Q))
  rw [Z2.entry_id]
  let C := Fin (Module.finrank (P k I) Q.E) ⊕ Fin (Module.finrank (P k I) Q.O)
  have sameOne (d e : DecidableEq C) :
      (letI := d; (1 : Matrix C C (P k I))) =
      (letI := e; (1 : Matrix C C (P k I))) := by
    rw [Subsingleton.elim d e]
  exact (framedEvenMatrix_id31 (powerEvenBasis31 Q) (powerOddBasis31 Q)).trans (sameOne _ _)

theorem framedPowerSeriesRow_comp31 (x : Q.E →ₗ[P k I] T.E) (y : Q.O →ₗ[P k I] T.O)
    (z : T.E →ₗ[P k I] V.E) (w : T.O →ₗ[P k I] V.O) :
    framedPowerSeriesRow31 (z.comp x) (w.comp y) =
      (Z2.literal (algebraMap k (P k I)) F).dg.m (show (0:ℤ)+0=0 from rfl)
        (framedPowerSeriesRow31 z w) (framedPowerSeriesRow31 x y) := by
  apply Subtype.ext
  change Z2.raw (algebraMap k (P k I)) (framedPowerSeriesRow31 (z.comp x) (w.comp y)) =
    Z2.raw (algebraMap k (P k I))
      ((Z2.literal (algebraMap k (P k I)) F).dg.m (show (0:ℤ)+0=0 from rfl)
        (framedPowerSeriesRow31 z w) (framedPowerSeriesRow31 x y))
  rw [Z2.entry_mul]
  exact framedEvenMatrix_comp31 (powerEvenBasis31 Q) (powerOddBasis31 Q)
    (powerEvenBasis31 T) (powerOddBasis31 T) (powerEvenBasis31 V) (powerOddBasis31 V) x y z w

#print axioms framedPowerSeriesRow_id31
#print axioms framedPowerSeriesRow_comp31
end HigherReconstruction.PointRecovery.Morita.Z2.FiniteMF
end
