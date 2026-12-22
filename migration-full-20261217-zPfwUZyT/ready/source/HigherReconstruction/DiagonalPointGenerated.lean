import HigherReconstruction.DiagonalPointQuasi
import HigherReconstruction.DiagonalRightTOne

/-!
# Generation of all ordinary Koszul layers by the single point

The negative cohomological shift selected by the y top form is removed
by iterating actual signed dg shifts. The only input on the equation in
the final theorem is the absence of terms of orders zero and one, plus
the chosen decomposition of the equation defining the point.
-/

namespace HigherReconstruction.DiagonalPoint
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalMixed DiagonalCurved
open DiagonalExterior DiagonalRect DiagonalResidue ExteriorFiniteBasis
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}
    (hb : Splits F b)
open DiagonalRight

theorem to_unshifted (h0 : constantCoeff F = 0)
    (Y : ModuleR (source (Coeff k I) (period * put (difference F))))
    (a : ℤ) : Generated Y (rep (residue F h0 a)) → Generated Y (rep (residue F h0 0)) := by
  induction a using Int.induction_on with
  | zero => exact id
  | succ i ih =>
    intro hg
    exact ih (((residue_shift h0 i).generated Y).mp hg)
  | pred i ih =>
    intro hg
    have h := ((residue_shift h0 (-(i:ℤ)-1)).generated Y).mpr hg
    rw [sub_add_cancel] at h
    exact ih h

theorem point_generates (h0 : constantCoeff F = 0) :
    Generated (rep (pair hb)) (rep (residue F h0 0)) :=
  to_unshifted h0 _ (offset I)
    (Generated.forward (pointMap hb h0) (point_quasi hb h0) Generated.base)

theorem ordinary_layers [DecidableEq I] [CharZero k] (h : Nonlinear F) (r : ℕ) :
    Generated (rep (pair hb)) (layer F r) :=
  from_residue h _ (point_generates hb h.zero) r

#print axioms to_unshifted
#print axioms point_generates
#print axioms ordinary_layers
end
end HigherReconstruction.DiagonalPoint
