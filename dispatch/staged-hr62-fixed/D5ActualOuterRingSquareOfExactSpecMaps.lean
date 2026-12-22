import D5ActualSectionPushoutOfSpecReads
import D5ActualOpenSpecSectionIsoOverOpen

/-! The precise local algebra input for finite locally free pullback:
the literal scalar map of each actual inverse Spec chart is a
categorical pushout on the structure sheaf sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {R S : CommRingCat.{u}}

def ofExactSpecMaps
    (g : Y ⟶ X) (π : X ⟶ Spec (CommRingCat.of B)) (π' : Y ⟶ Spec (CommRingCat.of A))
    (j : Spec R ⟶ X) (k : Spec S ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (old : CommRingCat.of B ⟶ R) (new : CommRingCat.of A ⟶ S) (face : R ⟶ S)
    (H : IsPushout (CommRingCat.ofHom (algebraMap B A)) old new face)
    (oldChart : j ≫ π = Spec.map old) (newChart : k ≫ π' = Spec.map new)
    (across : k ≫ g = Spec.map face ≫ j)
    (same : g ⁻¹ᵁ j.opensRange = k.opensRange) :
    NativeActualOuterRingSquare g j.opensRange
      (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π') := by
  refine ofBaseFirstIsPushout g j.opensRange
    (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π') ?_
  refine nativeActualSectionPushout_ofSpecReads g j.opensRange
    (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π')
    old new face H (nativeActualOpenSpecSectionIso j)
    (nativeActualOpenSpecSectionIso_overOpen k _ same) ?_ ?_ ?_
  · ext x
    exact nativeActualOpenSpecSectionIso_reads_scalar j π old oldChart x
  · ext x
    exact nativeActualOpenSpecSectionIso_overOpen_reads_scalar k _ same π' new newChart x
  · exact nativeActualOpenSpecSectionIso_overOpen_reads_pullback g j k face across same

#print axioms ofExactSpecMaps
end HigherReconstruction.D5ActualAffine.NativeActualOuterRingSquare
end
