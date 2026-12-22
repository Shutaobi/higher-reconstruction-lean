import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! The exact literal Flat equation underlying the frozen Koszul forward
bar relation at two inputs. It uses the original coordinate inclusion. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulTransferFlatArityTwo31 {p q n : ℤ} (e : p+q=n+1)
    (x : J I p → k) (y : J I q → k) :
    Square.diff b (into b false n (koszulTransferF231 A e x y)) +
        koszulSign k (p-1) • Square.product
          (into b false p (A.s p x)) (into b false q (A.s q y)) =
      into b false (n+1) (A.s (n+1) (koszulTransferM231 A e x y)) := by
  have h := congrArg (fun z : (SideData.KoszulC b).X (n+1) =>
    into b false (n+1) z) (koszulTransfer_arityTwo31 A e x y)
  change into b false (n+1) (_ + _) = into b false (n+1) _ at h
  rw [map_add,into_diff,koszulSignedLiftProduct31,map_smul,koszulLiftProduct31,into_mul] at h
  exact h

#print axioms koszulTransferFlatArityTwo31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
