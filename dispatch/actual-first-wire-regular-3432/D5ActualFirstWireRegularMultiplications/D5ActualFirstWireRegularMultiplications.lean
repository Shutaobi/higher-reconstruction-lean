import D5ActualFirstWireSecondIncidenceNonzero
import D5ActualBoolLinearRegularPair

/-! Genuine positive regular sequence pieces on both original
first affine ambient charts. The second multiplication acts on
the quotient by exactly the first original equation, not by a
different regular sequence or by the final hypersurface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]

theorem firstUActual_first_mul_inj :
    Function.Injective (fun x : FirstUProduct K => firstUProdWireB K * x) := by
  rw [firstUActualMonic_eq]
  exact boolLinearIncidence_first_mul_inj false (oldUV K) (firstUActualMonicOffset K)
theorem firstVActual_first_mul_inj :
    Function.Injective (fun x : FirstUProduct K => firstVProdWireA K * x) := by
  rw [firstVActualMonic_eq]
  exact boolLinearIncidence_first_mul_inj true (oldUV K) (firstVActualMonicOffset K)

abbrev FirstWireSingletonQuot (e : FirstUProduct K) :=
  FirstUProduct K ⧸ Ideal.span ({e} : Set (FirstUProduct K))
def firstWireSingletonMk (e : FirstUProduct K) : FirstUProduct K →+* FirstWireSingletonQuot K e :=
  Ideal.Quotient.mk (Ideal.span ({e} : Set (FirstUProduct K)))

theorem firstUActual_second_mul_inj :
    Function.Injective (fun x : FirstWireSingletonQuot K (firstUProdWireB K) =>
      firstWireSingletonMk K (firstUProdWireB K) (firstUProdWireC K) * x) := by
  rw [firstUActualMonic_eq]
  exact boolLinearIncidence_second_mul_inj false (oldUV K) (firstUActualMonicOffset K)
    (firstUProdWireC K) (firstUActual_second_eval_ne_zero K)

theorem firstVActual_second_mul_inj :
    Function.Injective (fun x : FirstWireSingletonQuot K (firstVProdWireA K) =>
      firstWireSingletonMk K (firstVProdWireA K) (firstVProdWireD K) * x) := by
  rw [firstVActualMonic_eq]
  exact boolLinearIncidence_second_mul_inj true (oldUV K) (firstVActualMonicOffset K)
    (firstVProdWireD K) (firstVActual_second_eval_ne_zero K)

#print axioms firstUActual_first_mul_inj
#print axioms firstVActual_first_mul_inj
#print axioms firstUActual_second_mul_inj
#print axioms firstVActual_second_mul_inj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
