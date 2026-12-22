import HigherReconstruction.DiagonalSelectedTransportedContact

/-! Returning along the original scalar map recovers the whole given split
record. No new maximal normal form is selected, and no claim about
commutation of normalization along the other embedding is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge
open scoped Classical

universe u v w w'
variable {k : Type u} {k₀ : Type v} [Field k] [Field k₀]
  {I : Type w} {J : Type w'} [Fintype I] [DecidableEq I] [Fintype J]

private theorem split_with_same_residual21 (D : Split k I J)
    (g : P k (Rest (axes D.y D.w D.o)))
    (hg : g ∈ (IsLocalRing.maximalIdeal (P k (Rest (axes D.y D.w D.o)))) ^ 3)
    (e : g = D.h) :
    (⟨D.y,D.w,D.o,D.coord,g,hg⟩ : Split k I J) = D := by
  subst g
  cases D
  rfl

theorem restored_change_same_split21 (D : Split k I J)
    (f : k₀ →+* k) (q : P k₀ I) (hq : MvPowerSeries.map f q = D.potential) :
    (D.restored f q hq).change f = D := by
  let R := (D.restored f q hq).change f
  have hr : R.h = D.h := by
    change MvPowerSeries.map f (shrinkP k₀ (axes D.y D.w D.o) q) = D.h
    rw [shrink_change,hq]
    exact splitF_read _ _ _ _
  exact split_with_same_residual21 D R.h R.order hr

#print axioms restored_change_same_split21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
