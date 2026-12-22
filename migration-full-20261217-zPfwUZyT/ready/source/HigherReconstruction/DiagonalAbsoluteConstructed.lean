import HigherReconstruction.DiagonalFieldResolution
import HigherReconstruction.DiagonalAbsoluteExplicit

/-!
# Absolute §2.2 without any resolution data

Take a product of iterated coinduced columns over the algebraic
envelope. Passing back to the completed algebra uses the particular
proved quasi-isomorphism dgAlpha. No finite-dimensionality or bounded
grading hypothesis enters the choice of resolution.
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



variable [DecidableEq I] (h : Nonlinear (embedPotential F))

def completedResolution (h : Nonlinear (embedPotential F)) : Resolution (regularL hb) :=
  (dgAlpha hb).coResolution (absoluteEnvelope_quasi hb h) (regularL hb)

def restrictedResolution : Resolution ((dgAlpha hb).res (completedResolution hb h).J) :=
  fieldResolution (absoluteAlgebra b) _

def absoluteKoszulConstructed :
    KoszulResult hb (completedResolution hb h) (restrictedResolution hb h) :=
  absoluteKoszulExplicit hb _ _ h

theorem absolute_zero_constructed :
    let a := absoluteKoszulConstructed hb h
    IsLocalRing (HHZero hb a) ∧ IsNilpotent (positiveHH hb a) ∧
      Nonempty ((HHZero hb a ⧸ positiveHH hb a) ≃+* DiagonalZero.T F) :=
  absolute_zero_explicit hb _ _ h

#print axioms completedResolution
#print axioms restrictedResolution
#print axioms absoluteKoszulConstructed
#print axioms absolute_zero_constructed
#check absoluteKoszulConstructed
end
end HigherReconstruction.DiagonalOrdinary
