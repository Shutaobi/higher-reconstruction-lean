import D5GeoActualCartanCentralTjurinaOriginalAmbient
import D5GeoActualCartanCentralTjurinaFormalRingComparison

/-! Comparison with the literal t=0 section of the completed
Katz–Morrison target. The original variable u is the actual image
of y and the whole original H₀ is killed in the Tjurina quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl
open HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalDuValTjurinaIdeal : Ideal (Chart.Ring3 K) :=
  Ideal.span {(MvPowerSeries.X Chart.Axis.x : Chart.Ring3 K),
    MvPowerSeries.X Chart.Axis.u * MvPowerSeries.X Chart.Axis.z,
    MvPowerSeries.X Chart.Axis.z ^ 2 + 4 * MvPowerSeries.X Chart.Axis.u ^ 3}

theorem originalDuValTjurinaIdeal_map :
    (originalDuValTjurinaIdeal K).map (oldTjurinaAmbientEquiv K).toRingHom = formalJacobianIdeal K := by
  rw [originalDuValTjurinaIdeal, formalJacobianIdeal_generators, Ideal.map_span,
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  simp [oldTjurinaAmbientEquiv_X, oldTjurinaVars, oldTjurinaAxis, map_ofNat]

#print axioms originalDuValTjurinaIdeal_map
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
