import D5ActualFirstWireIncidenceRatioDerivative
import Mathlib.Tactic.Ring

/-! On the actual D(A) and D(B) pivots of the same original
target, factorizations with the original equation AC+BD give
the exact transition of conormal equations and the ratio
Jacobian factor. These are raw polynomial identities, not
a claim that the union of these two opens covers the resolution. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable (K : Type u) [Field K]
variable {R : Type v} [CommRing R]
variable (f : FirstUProduct K →+* R) (i : R)

theorem firstURaw_second_from_originalF (ha : f (firstUProdA K) * i = 1) :
    f (firstUProdWireC K) =
      i * (f (firstUProdF K) - f (firstUProdWireB K) * f (firstUProdD K)) := by
  have h : f (firstUProdF K) - f (firstUProdWireB K) * f (firstUProdD K) =
      f (firstUProdA K) * f (firstUProdWireC K) := by
    rw [firstUProd_wire_expansion, map_add, map_mul, map_mul]
    ring
  rw [h, ← mul_assoc, show i * f (firstUProdA K) = 1 from (mul_comm _ _).trans ha, one_mul]

theorem firstVRaw_second_from_originalF (hb : f (firstUProdB K) * i = 1) :
    f (firstVProdWireD K) =
      i * (f (firstUProdF K) - f (firstVProdWireA K) * f (firstUProdC K)) := by
  have h : f (firstUProdF K) - f (firstVProdWireA K) * f (firstUProdC K) =
      f (firstUProdB K) * f (firstVProdWireD K) := by
    rw [firstVProd_wire_expansion, map_add, map_mul, map_mul]
    ring
  rw [h, ← mul_assoc, show i * f (firstUProdB K) = 1 from (mul_comm _ _).trans hb, one_mul]

theorem firstURaw_ratio_derivative_scaling (ha : f (firstUProdA K) * i = 1) :
    (actualFirstWireRawAmbientJet K f (firstUProdWireB K)).snd * i = -1 := by
  rw [actualFirstU_wireB_ratioDerivative, neg_mul, ha]

theorem firstVRaw_ratio_derivative_scaling (hb : f (firstUProdB K) * i = 1) :
    (actualFirstWireRawAmbientJet K f (firstVProdWireA K)).snd * i = -1 := by
  rw [actualFirstV_wireA_ratioDerivative, neg_mul, hb]

#print axioms firstURaw_second_from_originalF
#print axioms firstVRaw_second_from_originalF
#print axioms firstURaw_ratio_derivative_scaling
#print axioms firstVRaw_ratio_derivative_scaling
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
