import D5GeoActualCartanDeformationDirection
import D5GeoActualCartanCentralTjurinaBasis

/-! The coefficient-coordinate Kodaira–Spencer map is an isomorphism
into the actual central Jacobian quotient. This does not identify an
analytic semiuniversal base or claim the pullback to Cartan is étale. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

set_option linter.unusedSimpArgs false in
def signedDirectionsEquiv : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) where
  toFun := signedDirections K
  invFun v := ![-v 3, v 2, -v 1, v 0, v 4 / 2]
  left_inv v := by
    have h (a : K) : (2 * a) / 2 = a :=
      (div_eq_iff (by norm_num : (2 : K) ≠ 0)).mpr (mul_comm _ _)
    funext j
    fin_cases j <;> simp [signedDirections, h]
  right_inv v := by
    have h (a : K) : 2 * (a / 2) = a := mul_div_cancel₀ _ (by norm_num)
    funext j
    fin_cases j <;> simp [signedDirections, h]
  map_add' a b := by
    funext j
    fin_cases j <;> simp [signedDirections, mul_add]
    all_goals exact add_comm _ _
  map_smul' a v := by
    funext j
    fin_cases j <;> simp [signedDirections, Pi.smul_apply, smul_eq_mul, mul_left_comm]

omit [CharZero K] in
def actualD5KodairaSpencer (v : Fin 5 → K) : Ring K :=
  mk K ((deformationAxis K v).coeff 1)

def actualD5KodairaSpencerEquiv : (Fin 5 → K) ≃ₗ[K] Ring K :=
  (signedDirectionsEquiv K).trans (actualD5CentralTjurinaEquiv K)

theorem actualD5KodairaSpencerEquiv_reads (v : Fin 5 → K) :
    actualD5KodairaSpencerEquiv K v = actualD5KodairaSpencer K v := by
  change actualD5CentralTjurinaEquiv K (signedDirections K v) =
    mk K ((deformationAxis K v).coeff 1)
  rw [actualD5CentralTjurinaEquiv_apply, actualD5_deformationAxis_linear]

theorem actualD5KodairaSpencer_bijective : Function.Bijective (actualD5KodairaSpencer K) := by
  have h : (actualD5KodairaSpencerEquiv K : (Fin 5 → K) → Ring K) = actualD5KodairaSpencer K :=
    funext (actualD5KodairaSpencerEquiv_reads K)
  rw [← h]
  exact (actualD5KodairaSpencerEquiv K).bijective

#print axioms actualD5KodairaSpencerEquiv_reads
#print axioms actualD5KodairaSpencer_bijective
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
