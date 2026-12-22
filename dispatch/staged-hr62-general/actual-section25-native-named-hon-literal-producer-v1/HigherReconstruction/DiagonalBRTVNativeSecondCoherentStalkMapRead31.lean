import HigherReconstruction.DiagonalBRTVActualSYEntryCokStableMapsViaNativeSecond31
import HigherReconstruction.DiagonalBRTVOriginalProjectionCategory31

/-! On the actual original coherent ordinary map, the named native
second projection is literally two quotient functors applied to the
original stalk chain. No comparison with a different target is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeSecondCoherentProjection_stalkMap_read31
    {M N : Coh R} (f : M.M →ₗ[R] N.M) :
    (nativeSecondCoherentProjection31 R).map (X := (⟨M⟩ : OriginalCohCat31 R)) (Y := ⟨N⟩) f =
      (qPerf31 R).map ((qAc R).map
        (show object M ⟶ object N from StalkComplex.morphism f)) := rfl

#print axioms actualNativeSecondCoherentProjection_stalkMap_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
