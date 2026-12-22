import HigherReconstruction.DiagonalBRTVConstructedProjectivePrintedInverseMark21

/-! The same original printed Fold and canonical residue: conjugating an
endomorphism forward by the original PV arrow and back by the exact
inverse marked isomorphism recovers that endomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
open MvPowerSeries DiagonalOrdinary DiagonalMixed DiagonalRight PointRecovery
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {s : Fibre k R F} {b : I → P k I}
variable (a : Affine F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
variable (p : ConstructedProjectiveQuartetInputs31 s)
local notation "X₀" => printedInverseFoldPoint21 hb
local notation "Y₀" => printedInverseCanonicalResidue21 k R
local notation "S₀" => actualSYReferenceLiteralCokerFunctor31 k s a
local notation "G₀" => (p.syRoute21 a).originalHZeroEquiv31.functor
local notation "λ₀" => p.inverseCokerLaw21 a

def printedCanonicalPushEnd21 (hF : F ≠ 0) (f : (X₀) ⟶ (X₀)) : (Y₀) ⟶ (Y₀) :=
  inverseCokerMarkedPushEnd21 (S₀) (printedInverseFoldPV21 (s:=s) a h hb hF) f

def printedCanonicalPullEnd21 (hF : F ≠ 0) (g : (Y₀) ⟶ (Y₀)) : (X₀) ⟶ (X₀) :=
  inverseCokerMarkedPullEnd21 (S₀) (G₀) (λ₀) (printedInverseFoldPV21 (s:=s) a h hb hF) g

theorem printedCanonicalPullPushEnd21 (hF : F ≠ 0) (f : (X₀) ⟶ (X₀)) :
    printedCanonicalPullEnd21 a h hb p hF (printedCanonicalPushEnd21 (s:=s) a h hb hF f) = f :=
  inverseCokerMarkedPullPushEnd21 (S₀) (G₀) (λ₀) (printedInverseFoldPV21 (s:=s) a h hb hF) f

#print axioms printedCanonicalPushEnd21
#print axioms printedCanonicalPullEnd21
#print axioms printedCanonicalPullPushEnd21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
end
