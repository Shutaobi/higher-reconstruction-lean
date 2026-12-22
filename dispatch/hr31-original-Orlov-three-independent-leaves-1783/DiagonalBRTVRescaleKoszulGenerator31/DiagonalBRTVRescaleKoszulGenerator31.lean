import HigherReconstruction.DiagonalSelectedTwRescaleCok

/-! Internal coordinate comparison on the actual odd Koszul action.
The existing even-direction square is literally the chain square.
In the other direction the displayed u² compensates the inverse unit
on the degree-minus-one term, as required by transport of the
Koszul generator itself. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical BigOperators
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
  {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
  (a : Lift s t)
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem rescaleCoefficient_odd_as_uSq31 (x : P k I) :
    a.coefficient 1 x = (↑a.u : P k J)^2 * a.coefficient (-1) x := by
  have h := a.mul_coeff (show (2:ℤ)+(-1)=1 by decide) (1 : P k I) x
  rw [one_mul] at h
  have hs : a.coefficient 2 (1 : P k I) = (↑a.u : P k J)^2 := by
    rw [scales,map_one,mul_one,show (2:ℤ)=1+1 from rfl,zpow_add,zpow_one,Units.val_mul,pow_two]
  exact h.trans (congrArg (fun c : P k J => c * a.coefficient (-1) x) hs)

/-- The exact generator-action square on these two parity terms.
Equivalently theta_G acts as u² times the transported theta_F. -/
theorem rescaleKoszulGenerator_onPart31 (Q : Factor (P k I) F)
    (z : Q.size.part (P k I) 0) :
    (a.factor Q).d₀ (a.onPart Q.size 0 z) =
      (↑a.u : P k J)^2 • a.onPart Q.size (-1) (Q.d₀ z) := by
  apply Subtype.ext
  funext i
  change (∑ j, a.coefficient 1 (Q.D i j) * a.coefficient 0 (z.val j)) =
    (↑a.u : P k J)^2 * a.coefficient (-1) (∑ j, Q.D i j * z.val j)
  have hsum : (∑ j, a.coefficient 1 (Q.D i j) * a.coefficient 0 (z.val j)) =
      a.coefficient 1 (∑ j, Q.D i j * z.val j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (a.mul_coeff (add_zero (1:ℤ)) (Q.D i j) (z.val j)).symm
  exact hsum.trans (a.rescaleCoefficient_odd_as_uSq31 _)

#print axioms rescaleCoefficient_odd_as_uSq31
#print axioms rescaleKoszulGenerator_onPart31
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
