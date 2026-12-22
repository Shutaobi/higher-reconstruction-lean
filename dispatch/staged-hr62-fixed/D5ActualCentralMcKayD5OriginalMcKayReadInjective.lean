import D5ActualCentralMcKayD5OriginalNormalizedReadZero
import D5ActualCentralMcKayD5AmbientDuValMonicRemainder
import D5ActualCentralMcKayD5AmbientInvariantOrbitQuotRead

/-! Injectivity of the actual original H₀ quotient read, not of the
ambient substitution. The exact monic remainder has the same class
before applying the same actual f, and its entire read detects it. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]
local notation "P" => Chart.Ring3 K
local notation "Q" => OriginalD5DuValRing K
local notation "q" => (Ideal.Quotient.mk (originalD5DuValIdeal K))

theorem originalD5DuValMcKayRead_injective (i : K) (hi : i ^ 2 = -1) :
    Function.Injective (originalD5DuValMcKayRead K i hi) := by
  intro a b hab
  have hsub : originalD5DuValMcKayRead K i hi (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨w, hw⟩ :=
    (Ideal.Quotient.mk_surjective : Function.Surjective q) (a - b)
  let rem : P := originalD5AmbientDuValRemainderSeries K w
  have hq : q w = q rem := originalD5AmbientDuValRemainderSeries_quot K w
  have hF : originalD5McKayUpperAmbient K i rem = 0 := by
    calc
      _ = originalD5DuValMcKayRead K i hi (q rem) :=
        originalD5McKayUpperAmbient_eq_quotientRead K i hi rem
      _ = originalD5DuValMcKayRead K i hi (a - b) :=
        congrArg (fun z : Q => originalD5DuValMcKayRead K i hi z) (hq.symm.trans hw)
      _ = 0 := hsub
  have hrem : rem = 0 :=
    originalD5McKayUpperAmbient_normalized_eq_zero K i hi rem
      (fun d hd => originalD5AmbientDuValRemainderSeries_coeff_zero_of_one_lt_x K w d hd) hF
  apply sub_eq_zero.mp
  calc
    a - b = q rem := hw.symm.trans hq
    _ = 0 := by rw [hrem, map_zero]

#print axioms originalD5DuValMcKayRead_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
