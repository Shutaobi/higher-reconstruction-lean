import HigherReconstruction.DiagonalAmbientDerivativePoint
import HigherReconstruction.DiagonalAmbientDerivativeWalkLinear
import HigherReconstruction.DiagonalAmbientEndKLongRead
import HigherReconstruction.DiagonalWalkPoint

/-! # Restriction of the actual corrected derivative to End(K)

In the proof of manuscript §2.5, the mixed-probe derivative with the
constant correction -∂D agrees on the full one-object subcategory
with the already constructed bar representative. This statement is
at the chain level, before any ambient Hochschild presentation.
-/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalPowerBoxes DiagonalOrdinary DiagonalWeights DiagonalMixed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open BarTriangular BarCoderivation BarMarked
open Characteristic.DiagonalBar.Paint

universe u v
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {b : I → P k I} {F : P k I}

set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

namespace FirstJet.Chart
variable {T : Finset I} (C : Chart T b) (j : I) (hj : coordDeriv (R:=k) j C.F = 0)
local notation "B" => Table.single (ordinaryAlgebra b)
local notation "P₀" => (fun x : C.geometry.Obj => Subtype.val x)
local notation "A" => (Z2.chartCorrectedCycle P₀ j hj)
local notation "W" => (Signed.toWalk (fullFrame b) (Vector.velocity j C.hb hj))

/-- Every homogeneous input word gives the same actual arrow at K.
The two short cases use the same ordinaryIso as the literal inclusion;
all longer coefficients vanish on both sides. -/
theorem velocity_fits_actual_point :
    Table.Walk.Fits C.wholeIn (W).terms (A).terms := by
  intro x y n w e
  cases w with
  | nil =>
    have hn : (1 : ℤ) = n := by simpa only [Walk.deg_nil,zero_add] using e
    subst n
    change C.wholeIn.push _ _ 1 ((W).terms (.nil _) (n:=1) rfl) =
      Z2.chartCorrectedTerms P₀ j (.nil _) (n:=1) rfl
    rw [velocity_term_nil,map_neg,Z2.chartCorrectedTerms_nil]
    exact congrArg Neg.neg (point_correction_agrees C.hb j).symm
  | @cons y z p a w =>
    cases w with
    | nil =>
      have hn : p = n := by rw [Walk.deg_cons,Walk.deg_nil] at e; omega
      cases hn
      change C.wholeIn.push _ _ p ((W).terms (Walk.cons a (.nil _))
        (by rw [Walk.deg_cons,Walk.deg_nil]; omega)) =
        Z2.chartCorrectedTerms P₀ j
          (Walk.cons (C.wholeIn.push _ _ p a) (.nil _)) (n:=p)
          (by rw [Walk.deg_cons,Walk.deg_nil]; omega)
      rw [velocity_term_one,Z2.chartCorrectedTerms_one]
      exact (point_derivative_agrees C.hb j p a).symm
    | cons d w =>
      let v := Walk.cons a (Walk.cons d w)
      have ev : v.deg + 1 = n := by simpa only [v,zero_add] using e
      change C.wholeIn.push _ _ n ((W).terms v ev) =
        Z2.chartCorrectedTerms P₀ j (v.map C.wholeIn) (n:=n)
          (by rw [Walk.deg_map]; exact ev)
      have hv : 2 ≤ v.arity := by
        dsimp only [v]
        rw [Walk.arity_cons,Walk.arity_cons]
        omega
      have hm : 2 ≤ (v.map C.wholeIn).arity := by
        dsimp only [v]
        rw [Walk.map_cons,Walk.map_cons,Walk.arity_cons,Walk.arity_cons]
        omega
      rw [velocity_term_many C.hb j hj v ev hv,map_zero,
        Z2.chartCorrectedTerms_many P₀ j _ _ hm]

/-- This is equality of the original representatives on End(K),
not a hypothesis of class compatibility or an ambient isomorphism. -/
theorem ambient_derivative_restrict_eq_velocity :
    Table.Walk.Cycle.restrict C.whole_total A = W := by
  apply Signed.ext (p:=0)
  funext x y n w e
  exact (C.whole_total x y n).injective
    ((Table.Walk.Cycle.restrict_eq C.whole_total A w e).trans
      (velocity_fits_actual_point C j hj w e).symm)

#print axioms velocity_fits_actual_point
#print axioms ambient_derivative_restrict_eq_velocity
end FirstJet.Chart
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
