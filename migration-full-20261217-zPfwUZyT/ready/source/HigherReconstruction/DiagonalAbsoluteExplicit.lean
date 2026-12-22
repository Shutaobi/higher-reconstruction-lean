import HigherReconstruction.DiagonalAbsoluteRestriction
import HigherReconstruction.DiagonalThickYoneda
import HigherReconstruction.DiagonalAbsoluteLocal

/-!
# §2.2: absolute comparison on any such choices of K-injective resolutions

The four previously separated comparison principles are all theorems.
The inputs R and U are resolution data; this does not construct them.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalForms


variable (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
variable [DecidableEq I]

def absoluteKoszulExplicit (h : Nonlinear (embedPotential F)) : KoszulResult hb R U :=
  absoluteKoszulRestriction hb R U h (thickYoneda _)

theorem absolute_zero_explicit (h : Nonlinear (embedPotential F)) :
    let a := absoluteKoszulExplicit hb R U h
    IsLocalRing (HHZero hb a) ∧ IsNilpotent (positiveHH hb a) ∧
      Nonempty ((HHZero hb a ⧸ positiveHH hb a) ≃+* DiagonalZero.T F) :=
  lemma22_zero hb (absoluteKoszulExplicit hb R U h) h

#print axioms absoluteKoszulExplicit
#print axioms absolute_zero_explicit
#check absoluteKoszulExplicit
end
end HigherReconstruction.DiagonalOrdinary
