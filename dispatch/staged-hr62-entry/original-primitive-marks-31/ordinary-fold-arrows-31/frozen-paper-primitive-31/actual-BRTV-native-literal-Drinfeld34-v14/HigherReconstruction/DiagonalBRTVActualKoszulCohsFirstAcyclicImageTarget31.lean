import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeImageTarget31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicImageDatum31

/-! The actual functor is onto the identical labels and onto H⁰,
and its chosen-cone image is the already defined native H⁰ quasi class.
The actual proofs are supplied as whole terms to the abstract target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (StrictClosedZeroConeImageTarget31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstStrictProjection_objSurj31 (F : P k I) :
    Function.Surjective (actualKoszulCohsStrictToHZero31 F).obj := by
  rintro ⟨A⟩
  exact ⟨A,rfl⟩

theorem actualKoszulCohsFirstAcyclicImageTarget31 (F : P k I) :
    StrictClosedZeroConeImageTarget31 (actualKoszulCohsFirstAcyclicImageDatum31 F)
      (actualKoszulCohsStrictToHZero31 F) (actualKoszulCohsChosenAcyclicConeProperty31 F)
      (actualKoszulCohsHZeroQuasi31 F) :=
  ⟨actualKoszulCohsFirstAcyclicImageDatum_projection31 F,
    actualKoszulCohsFirstAcyclicImageDatum_property31 F,
    actualKoszulCohsFirstStrictProjection_objSurj31 F,
    @actualKoszulCohsAcyclicIso_mapSurj31 k I _ F,
    (actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31 F).symm⟩

#print axioms actualKoszulCohsFirstStrictProjection_objSurj31
#print axioms actualKoszulCohsFirstAcyclicImageTarget31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
