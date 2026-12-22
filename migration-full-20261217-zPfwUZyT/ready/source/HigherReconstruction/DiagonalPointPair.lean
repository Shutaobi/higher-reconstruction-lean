import HigherReconstruction.DiagonalStabilization
import HigherReconstruction.DiagonalCurvedHom

/-!
# Y and its coordinate contractions, before the dual top-pairing shift

Use Y = Hom(K(y,su), K(z,u)) with its actual integer degrees. This is
the unshifted Y acting in Φ. The augmentation selecting the top y-column
is a separate construction; it cannot be confused with this action.
-/

namespace HigherReconstruction.DiagonalMixed
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalCurved ExteriorFiniteBasis

variable {k I : Type*} [Field k] [Fintype I]
    {F : MvPowerSeries I (Periodic k)} {b : I → MvPowerSeries I (Periodic k)}

def pair (hb : Splits F b) : Object (Coeff k I) (S k I) (End (Coeff k I) I)
    (period * put (difference F)) where
  part := piece (exteriorPiBasis (S k I) I) (weight (Fintype.card I))
  D := mixed (point b z 1) (point b y ratio)
  homogeneous := mixed_wt _ _ (point_degree _ _ _) (point_degree _ _ _)
  square f := by
    have hz : HasSubst (z (R := Periodic k) (I := I)) :=
      hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)
    rw [mixed_square _ _ _ _ (point_odd _ _ _) (point_odd _ _ _)
      (point_square _ _ _ hb hz) (point_square _ _ _ hb y_ok)]
    rw [one_mul,difference,map_sub,mul_sub]

variable [DecidableEq I] (hb : Splits F b)

def killZ (i : I) : Kills (pair hb) (z i) where
  H := left (Pi.single i 1)
  degree := left_wt _ (basis_zero _ i)
  eqn f := by
    rw [← IsScalarTower.algebraMap_smul (S k I) (z i)]
    exact left_homotopy _ _ _ _ (point_kill b z 1 i) f

def killY (i : I) : Kills (pair hb) (y i) where
  H := right (Pi.single i 1)
  degree := right_wt _ (basis_zero _ i)
  eqn f := by
    rw [← IsScalarTower.algebraMap_smul (S k I) (y i)]
    exact right_homotopy _ _ _ _ (point_odd _ _ _) (point_odd _ _ _)
      (point_kill b y ratio i) f

#print axioms pair
#print axioms killZ
#print axioms killY
end
end HigherReconstruction.DiagonalMixed
