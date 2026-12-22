import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorRestriction31
import HigherReconstruction.DiagonalWalkActualTensorGraphLiteralLegs31

/-! On both literal frozen Keller graph legs the comparison P
commutes with the exact original tensor restriction, and the same
map is a chain map in the ordinary suspended convention.  No
quasi-isomorphism or density assertion is made here. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {r : ℤ}
set_option maxHeartbeats 1320000
set_option synthInstance.maxHeartbeats 150000

theorem nativeOrdinaryLowenTensorRightGraph31 (F : L.Embedding M)
    (R : NativeHochTensorCochains31 (Graph.glue F) r) :
    (nativeHochTensorArityGauge31 M r ((nativeHochActualTensorPull31 (Hoch.right_total F)).app r R) =
      (nativeHochActualTensorPull31 (Hoch.right_total F)).app r
        (nativeHochTensorArityGauge31 (Graph.glue F) r R)) ∧
    ((nativeOrdinaryLowenTensorCochain31 M).d r ((nativeHochActualTensorPull31 (Hoch.right_total F)).app r R) =
      (nativeHochActualTensorPull31 (Hoch.right_total F)).app (r+1)
        ((nativeOrdinaryLowenTensorCochain31 (Graph.glue F)).d r R)) :=
  ⟨nativeHochTensorArityGauge_restrict31 (Hoch.right_total F) R,
    nativeOrdinaryLowenTensorPull_comm31 (Hoch.right_total F) R⟩

theorem nativeOrdinaryLowenTensorLeftGraph31 (F : L.Embedding M)
    (R : NativeHochTensorCochains31 (Graph.glue F) r) :
    (nativeHochTensorArityGauge31 L r ((nativeHochActualTensorPull31 (Hoch.left_total F)).app r R) =
      (nativeHochActualTensorPull31 (Hoch.left_total F)).app r
        (nativeHochTensorArityGauge31 (Graph.glue F) r R)) ∧
    ((nativeOrdinaryLowenTensorCochain31 L).d r ((nativeHochActualTensorPull31 (Hoch.left_total F)).app r R) =
      (nativeHochActualTensorPull31 (Hoch.left_total F)).app (r+1)
        ((nativeOrdinaryLowenTensorCochain31 (Graph.glue F)).d r R)) :=
  ⟨nativeHochTensorArityGauge_restrict31 (Hoch.left_total F) R,
    nativeOrdinaryLowenTensorPull_comm31 (Hoch.left_total F) R⟩

#print axioms nativeOrdinaryLowenTensorRightGraph31
#print axioms nativeOrdinaryLowenTensorLeftGraph31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
