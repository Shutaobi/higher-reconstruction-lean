import D5ActualCechCentralCutProjectionZeroSlot
import D5ActualPointwiseSectionsOnChartPrincipal
import D5ActualMarkedScalarBasisGlueProjection

/-! Glue the old one's actual tensor projections on the inverse
central affine atlas. The resulting p′ and its e₀ split are proved
from the original j/p and the true signed zero reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualGlobalHZeroWithRead
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
variable (sq : ∀ s : Finset (Fin m), s.Nonempty →
  NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
local notation "V" => nativeActualInverseAtlas g U
local notation "E" => NativeActualCechEndSlot U T

theorem actualCut_pulledOriginalProjector_glues_same_split
    (P : NativeActualCechLocalizedFaces U T)
    (red : End T → End T')
    (readRed :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      letI : ∀ s, Algebra B (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ x, nativeActualCechOriginalAugmentation T' V aY (red x) =
        (NativeActualCechPullbackData.ofAffineUnit η h sq).actualTimeCutZeroAlgHom P
          (nativeActualCechOriginalAugmentation T U aX x))
    (cover : (⨆ j, V j) = ⊤)
    {R : Intersection m 0 → CommRingCat.{u}}
    (κ : ∀ s : Intersection m 0, Spec (R s) ⟶ Y) [∀ s, IsOpenImmersion (κ s)]
    (realOpen : ∀ s, nativeActualCechZeroOpen V s = (κ s).opensRange)
    (point : ∀ s, NativeActualTPointwiseSplit T' (κ s).opensRange)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (oldSplit : j ≫ p = 𝟙 (nativeStructureModule X)) :
    ∃ p' : T' ⟶ nativeStructureModule Y,
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) ∧
      p' ≫ η.pulledUnitInclusion j = red (p ≫ j) := by
  let e' : End T' := red (p ≫ j)
  let j' : nativeStructureModule Y ⟶ T' := η.pulledUnitInclusion j
  have atlasCover : (⨆ s : Intersection m 0, (κ s).opensRange) = ⊤ :=
    (congrArg iSup (funext fun s => (realOpen s).symm)).trans (nativeActualCechZeroOpen_cover V cover)
  let q (s : Intersection m 0) := nativeActualScalarMapOpenCongr (realOpen s)
    (pulledOriginalProjectionOnZeroSlot η h p s)
  have qOne (s : Intersection m 0) : q s (j'.val.app (op (κ s).opensRange) (1 : chartRing (κ s).opensRange)) = 1 :=
    nativeActualScalarMapOpenCongr_splitOne (realOpen s) j' _
      (pulledOriginalProjectionOnZeroSlot_splitOne η h j p oldSplit s)
  have qMark (s : Intersection m 0) (x : chartSections (κ s).opensRange T') :
      j'.val.app (op (κ s).opensRange) (q s x) = evalLinear (κ s).opensRange T' e' x := by
    refine nativeActualScalarMapOpenCongr_mark (realOpen s) j' e' _ ?_ x
    apply LinearMap.ext
    exact actualCut_pulledOriginalProjectionOnZeroSlot_mark η h sq P red readRed j p (p ≫ j) rfl s
  let data := NativeActualMarkedScalarBasis.fromActualChartProjections κ atlasCover j' e' q qOne qMark
    (nativeActualAtlasBasic_modLocalizes_of_pointwise κ point)
  exact ⟨data.gluedProjection, data.gluedProjection_split, data.gluedProjection_mark⟩

#print axioms actualCut_pulledOriginalProjector_glues_same_split
end HigherReconstruction.D5ActualAffine
end
