import D5ActualAffineCBHRepDeltaGaugeConj
import D5ActualAffineCBHRepDeltaCornerBlock

/-! A block gauge fixes each matrix in the actual rank-one extending
corner. This is the ordinary matrix statement over any test algebra,
including nilpotent base coefficients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat E)

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

theorem gauge_fixes_extendingMatrix (g : BlockGauge S) (M : Mat S)
    (hL : E S none * M = M) (hR : M * E S none = M) :
    deltaConjHom (R := R) g.val M = M := by
  let f : Mat S →ₐ[S] Mat S := deltaConjHom g.val
  change f M = M
  have hs : M = M 0 0 • E S none := by
    calc
      M = Matrix.single 0 0 (M 0 0) := extendingMatrix_single M hL hR
      _ = M 0 0 • E S none := by
        change Matrix.single 0 0 (M 0 0) = M 0 0 • Matrix.single 0 0 (1 : S)
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have he : f (E S none) = E S none := deltaConjHom_fixes (R := S) g.val _ (g.property none)
  calc
    f M = f (M 0 0 • E S none) := congrArg f hs
    _ = M 0 0 • E S none := by rw [map_smul, he]
    _ = M := hs.symm

#print axioms gauge_fixes_extendingMatrix
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
