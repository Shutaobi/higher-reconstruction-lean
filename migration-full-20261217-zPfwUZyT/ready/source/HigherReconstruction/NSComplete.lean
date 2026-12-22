import HigherReconstruction.NSTest
import HigherReconstruction.D5GeoAdicCriteria
import HigherReconstruction.DiagonalBRTVComplete
import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! Complete noetherian hypotheses on every original ordinary fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open D5Contact.Formal.Geometry IsLocalRing PointRecovery
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [Fintype I] [DecidableEq I] {F : MvPowerSeries I k} (p : Fibre k R F)
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

omit [Fintype I] [DecidableEq I] in
theorem closed_image :
    (maximalIdeal (MvPowerSeries I k)).map p.π.toRingHom = maximalIdeal R := by
  have e : (maximalIdeal R).comap p.π.toRingHom = maximalIdeal (MvPowerSeries I k) :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective p.π.toRingHom p.onto)
  rw [← e]
  exact Ideal.map_comap_of_surjective p.π.toRingHom p.onto (maximalIdeal R)

include p in
omit [DecidableEq I] in
theorem complete_original : IsAdicComplete (maximalIdeal R) R := by
  letI := p.noetherian
  letI := Projector.base_complete k I
  have pre := Jets.precomplete_quotient (I:=maximalIdeal (MvPowerSeries I k))
    p.π.toRingHom p.onto
  rw [p.closed_image] at pre
  exact { toIsPrecomplete := pre
          toIsHausdorff := IsHausdorff.of_isLocalRing _ R
            (Ideal.IsMaximal.ne_top (inferInstance : (maximalIdeal R).IsMaximal)) }

omit [Fintype I] [DecidableEq I] [IsLocalRing R] in
theorem principal_regular (h : F ≠ 0) :
    RingHom.ker p.π = Ideal.span {F} ∧ Function.Injective (fun t => F * t) :=
  ⟨p.kernel,fun _ _ e => mul_left_cancel₀ h e⟩

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end

/-! Check all declared kernel dependencies in this module. -/
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.closed_image
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.complete_original
#print axioms HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.principal_regular
