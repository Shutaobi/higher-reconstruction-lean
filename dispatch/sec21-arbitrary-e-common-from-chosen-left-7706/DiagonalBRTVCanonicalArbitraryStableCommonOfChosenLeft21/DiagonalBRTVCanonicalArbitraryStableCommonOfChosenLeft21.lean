import HigherReconstruction.DiagonalBRTVCanonicalArbitraryStableRightPaddedQuartet21
import HigherReconstruction.DiagonalBRTVCanonicalKnorrerCommon21

/-! The one common localized padded model, for the actual arbitrary
stable equivalence e, needs only the packet on its left chart. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.Hyperbolic

variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def canonicalCommonOfChosenStableLeft21
    (E : Equation k I R) (F : Equation k J S) {m n : ℕ}
    (e : rings E.F m ≃ₐ[k] rings F.F n)
    (pL :
      letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
      ConstructedProjectiveQuartetInputs31
        (Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m))) :
    Common e := by
  letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
  exact canonicalKnorrerCommon21 (m:=m) (n:=n) e E.nz F.nz pL
    (canonicalRightPaddedQuartetOfChosenStableLeft21 E F (m:=m) (n:=n) e pL)

#print axioms canonicalCommonOfChosenStableLeft21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
