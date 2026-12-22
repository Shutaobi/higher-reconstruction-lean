import HigherReconstruction.DiagonalBRTVCanonicalArbitraryStableCommonOfChosenLeft21
import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21

/-! The whole-category hop for the given, arbitrary stable witness.
Use the single common localized model built from its actual left
padded packet. The finite-End cut is a separate subsequent step. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open FormalDiagonalHessian PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Fibre BRTV.Hyperbolic BRTV.SYStalk.OmegaCup31

variable {k I J R S : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing S] [Algebra k S] [IsLocalRing S]
local notation "X₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "Y₀" => actualSYReferenceSingularity31 k (R:=S)

def canonicalWholeOfChosenArbitraryStableLeft21
    (E : Equation k I R) (F : Equation k J S) {m n : ℕ}
    (e : rings E.F m ≃ₐ[k] rings F.F n)
    (pL : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv E.coords))
    (pR : ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv F.coords))
    (padL :
      letI : IsLocalRing (rings E.F m) := canonicalArbitraryPadLocal21 E.F E.sing m
      ConstructedProjectiveQuartetInputs31
        (Fibre.ofEquiv (F := iterate E.F m) (AlgEquiv.refl : rings E.F m ≃ₐ[k] rings E.F m)))
    (period : Periodicity k) (P : PerfModel (X₀).model) (Q : PerfModel (Y₀).model) :
    OnPerfect (X₀).model (Y₀).model :=
  Hyperbolic.full period E.nz F.nz E.sing F.sing
    (E.canonicalCommonOfChosenStableLeft21 F (m:=m) (n:=n) e padL)
    (pL.orlov31 (BRTV.affine E.nz)) (pR.orlov31 (BRTV.affine F.nz)) P Q

#print axioms canonicalWholeOfChosenArbitraryStableLeft21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
