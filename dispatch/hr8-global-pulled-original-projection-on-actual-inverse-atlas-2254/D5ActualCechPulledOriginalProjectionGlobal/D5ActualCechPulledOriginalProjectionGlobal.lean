import D5ActualCechPulledOriginalProjectionZeroSlot
import D5ActualMarkedBasisFromChartProjections
import D5ActualMarkedScalarBasisGlueProjection

/-! On the actual inverse affine atlas, the original marked splitting
has a global pullback uniquely determined by the natural unit and by the
actual H⁰ comparison. The affine chart identifications and actual
principal module localizations are explicit inputs; no target projection
or independent target marking is assumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable (η : NativeActualRelativeSectionUnit g T T')
variable (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))

variable (sq : ∀ s : Finset (Fin m), s.Nonempty →
  NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
variable {P : NativeActualCechLocalizedFaces U T}

theorem pulledOriginalProjector_exists_globalProjection
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (cover : (⨆ i, U i) = ⊤)
    {R : Intersection m 0 → CommRingCat.{u}}
    (κ : ∀ s : Intersection m 0, Spec (R s) ⟶ Y) [∀ s, IsOpenImmersion (κ s)]
    (realOpen : ∀ s, nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s = (κ s).opensRange)
    (modLoc : ∀ b : Σ s : Intersection m 0, R s, NativeActualModuleLocalizes (κ b.1).opensRange
      (nativeActualAtlasBasicOpen κ b) (nativeActualChartBasicOpen_le (κ b.1) b.2) T'
      (nativeActualAtlasBasicPowers κ b))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (split : j ≫ p = 𝟙 (nativeStructureModule X)) (mark : p ≫ j = e₀) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    ∃ p' : T' ⟶ nativeStructureModule Y,
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) ∧
      p' ≫ η.pulledUnitInclusion j = H.ringIso ((1 : A) ⊗ₜ[B] e₀) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  let e' : End T' := H.ringIso ((1 : A) ⊗ₜ[B] e₀)
  let j' : nativeStructureModule Y ⟶ T' := η.pulledUnitInclusion j
  have atlasCover : (⨆ s : Intersection m 0, (κ s).opensRange) = ⊤ :=
    (congrArg iSup (funext fun s => (realOpen s).symm)).trans
      (nativeActualCechZeroOpen_cover (nativeActualInverseAtlas g U) (nativeActualInverseAtlas_cover g U cover))
  let q (s : Intersection m 0) := nativeActualScalarMapOpenCongr (realOpen s)
    (pulledOriginalProjectionOnZeroSlot η h p s)
  have qOne (s : Intersection m 0) : q s (j'.val.app (op (κ s).opensRange) (1 : chartRing (κ s).opensRange)) = 1 :=
    nativeActualScalarMapOpenCongr_splitOne (realOpen s) j' _
      (pulledOriginalProjectionOnZeroSlot_splitOne η h j p split s)
  have qMark (s : Intersection m 0) (x : chartSections (κ s).opensRange T') :
      j'.val.app (op (κ s).opensRange) (q s x) = evalLinear (κ s).opensRange T' e' x := by
    refine nativeActualScalarMapOpenCongr_mark (realOpen s) j' e' _ ?_ x
    apply LinearMap.ext
    exact pulledOriginalProjectionOnZeroSlot_mark η h sq H j p e₀ mark s
  let data := NativeActualMarkedScalarBasis.fromActualChartProjections κ atlasCover j' e' q qOne qMark modLoc
  exact ⟨data.gluedProjection, data.gluedProjection_split, data.gluedProjection_mark⟩

#print axioms pulledOriginalProjector_exists_globalProjection
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
