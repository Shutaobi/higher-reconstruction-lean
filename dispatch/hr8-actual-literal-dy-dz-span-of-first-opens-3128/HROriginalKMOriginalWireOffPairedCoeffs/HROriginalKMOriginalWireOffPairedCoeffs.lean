import HROriginalKMFiveRootPolynomial

/-! Exact even and odd Weyl coefficients after the literal first
pair is opposite; these are identities of the same sigmaFive used
by the original affine arc map. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffPairedCoeffs
open HROriginalKMFiveRootPolynomial

variable {R : Type*} [CommRing R] (b : Fin 5 → R) (h : b 1 = -b 0)
local notation "M" => (b 2 + b 3 + b 4)
local notation "N" => (b 2 * b 3 + b 2 * b 4 + b 3 * b 4)
local notation "L" => (b 2 * b 3 * b 4)

include h

theorem pairedSigma1 : sigmaFive b 1 = M := by
  rw [sigmaFive_eq1, h]
  ring

theorem pairedSigma2 : sigmaFive b 2 = N - b 0 ^ 2 := by
  rw [sigmaFive_eq2, h]
  ring

theorem pairedSigma3 : sigmaFive b 3 = L - b 0 ^ 2 * M := by
  rw [sigmaFive_eq3, h]
  ring

theorem pairedSigma4 : sigmaFive b 4 = -(b 0 ^ 2) * N := by
  rw [sigmaFive_eq4, h]
  ring

theorem pairedSigma5 : sigmaFive b 5 = -(b 0 ^ 2) * L := by
  rw [sigmaFive_eq5, h]
  ring

theorem pairedOriginalP (Z : R) :
    Z ^ 2 - sigmaFive b 2 * Z + sigmaFive b 4 = (Z + b 0 ^ 2) * (Z - N) := by
  rw [pairedSigma2 b h, pairedSigma4 b h]
  ring

theorem pairedOriginalS (Z : R) :
    sigmaFive b 1 * Z - sigmaFive b 3 = M * (Z + b 0 ^ 2) - L := by
  rw [pairedSigma1 b h, pairedSigma3 b h]
  ring

#print axioms pairedSigma1
#print axioms pairedSigma2
#print axioms pairedSigma3
#print axioms pairedSigma4
#print axioms pairedSigma5
#print axioms pairedOriginalP
#print axioms pairedOriginalS
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffPairedCoeffs
