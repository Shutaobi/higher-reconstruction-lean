import HigherReconstruction.DiagonalSelectedSplitChange
import HigherReconstruction.PeifferJetTransfer
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small Moser.AffineZariski
universe u v w
variable {k k₀ : Type u} {K : Type v} [Field k] [Field k₀] [Field K] [CharZero k]
  {I I' J J' : Type w} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype I'] [DecidableEq I'] [Fintype J']
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

omit [CharZero k] in
/-- Return contact on the same residual rings and exactly the two descended
full equations from the chosen-generator packet. The input is the complex
contact conclusion, e.g. the selected normalized A5 route on the two
restored split charts. No scalar period has to descend separately. -/
theorem contact_of_full_descent (D : Split k I J) (E : Split k I' J')
    (f : k₀ →+* k) (ι : k₀ →+* K) (q₀ : P k₀ I) (q₁ : P k₀ I')
    (h₀ : MvPowerSeries.map f q₀ = D.potential)
    (h₁ : MvPowerSeries.map f q₁ = E.potential)
    (size : Fintype.card D.residual = Fintype.card E.residual)
    (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (hc : Contact
      (MvPowerSeries.map ι (shrinkP k₀ (axes D.y D.w D.o) q₀))
      (MvPowerSeries.map ι (shrinkP k₀ (axes E.y E.w E.o) q₁))) :
    Contact D.h E.h := by
  letI : Algebra k₀ k := f.toAlgebra
  letI : Algebra k₀ K := ι.toAlgebra
  let r₀ := shrinkP k₀ (axes D.y D.w D.o) q₀
  let r₁ := shrinkP k₀ (axes E.y E.w E.o) q₁
  have z := ContactDescent.transfer k₀ k K ch nul size r₀ r₁ hc
  have H₀ : MvPowerSeries.map f r₀ = D.h := by
    change MvPowerSeries.map f (shrinkP k₀ (axes D.y D.w D.o) q₀) = D.h
    rw [shrink_change,h₀]
    exact splitF_read _ _ _ _
  have H₁ : MvPowerSeries.map f r₁ = E.h := by
    change MvPowerSeries.map f (shrinkP k₀ (axes E.y E.w E.o) q₁) = E.h
    rw [shrink_change,h₁]
    exact splitF_read _ _ _ _
  change Contact (MvPowerSeries.map f r₀) (MvPowerSeries.map f r₁) at z
  rwa [H₀,H₁] at z

#print axioms contact_of_full_descent
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
