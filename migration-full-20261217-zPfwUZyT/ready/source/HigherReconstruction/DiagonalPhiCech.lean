import HigherReconstruction.DiagonalPointPair
import HigherReconstruction.DiagonalRectangular

/-!
# Čech comparison on the actual ΦΔ

Here ΦΔ is the homogeneous Hom out of the closed-point factorization
Y=Hom(K(y,su),K(z,u)), not an unspecified complex with a prescribed
null action. The only choice is the splitting of F used to define K.
The telescope and its shifted augmentation are inherited from the
explicit dual Koszul construction. This is an underlying-complex
comparison, not an assertion that the contracting maps are L-linear.
-/

namespace HigherReconstruction.DiagonalPhi
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal DiagonalWeights DiagonalCurved DiagonalMixed
open DiagonalEnd DiagonalTower DiagonalCech

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I]
    (F : MvPowerSeries I (Periodic k))

def diagonal : Object (Coeff k I) (S k I) (ExteriorAlgebra (S k I) (V k I))
    (period * put (difference F)) where
  part := vectors (extB k I) (weight (Fintype.card (Option I)))
  D := DDelta F
  homogeneous := degree_on_vectors _ _ (dDelta_degree F)
  square x := by
    rw [← Module.End.mul_apply,DDelta_square,scalar_apply]

variable {F} {b : I → MvPowerSeries I (Periodic k)} (hb : Splits F b)

def phi : Cochain.{max u v,max u v} (Coeff k I) := hom (pair hb) (diagonal F)

variable [DecidableEq I]

def phiNullZ (i : I) : NullAction (phi hb) (z i) :=
  preNull _ _ (killZ hb i)

def phiNullY (i : I) : NullAction (phi hb) (y i) :=
  preNull _ _ (killY hb i)

theorem phi_hocolim_quasi :
    Quasi (augment (phi hb) (fun i : I ⊕ I => X i) (axes I)).fromHocolim :=
  closed_point _ (phiNullZ hb) (phiNullY hb)

#print axioms diagonal
#print axioms phiNullZ
#print axioms phiNullY
#print axioms phi_hocolim_quasi
end
end HigherReconstruction.DiagonalPhi
