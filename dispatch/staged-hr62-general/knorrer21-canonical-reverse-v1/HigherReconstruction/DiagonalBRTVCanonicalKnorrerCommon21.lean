import HigherReconstruction.DiagonalKnorrerCommon
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31

/-! Both padded presentations use the same canonical bounded singular
model.  The right presentation is the one induced by the given stable
algebra equivalence; neither a second middle model nor an extra comparison
between two singular models is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k I I' : Type u} [Field k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {F : P k I} {G : P k I'} {m n : ℕ}
variable [IsLocalRing (rings F m)]

/-- Apply the same constructed-projective Orlov comparison to the two
literal presentations of the one padded quotient. -/
def canonicalKnorrerCommon21 (e : rings F m ≃ₐ[k] rings G n)
    (hF : F ≠ 0) (hG : G ≠ 0)
    (left : Fibre.ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate F m) (AlgEquiv.refl : rings F m ≃ₐ[k] rings F m)))
    (right : Fibre.ConstructedProjectiveQuartetInputs31
      (Fibre.ofEquiv (F := iterate G n) e)) : Common e where
  singular := actualSYReferenceSingularity31 k (R := rings F m)
  left := left.orlov31 (affine (iterate_nz hF m))
  right := right.orlov31 (affine (iterate_nz hG n))

#print axioms canonicalKnorrerCommon21
#check canonicalKnorrerCommon21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
end
