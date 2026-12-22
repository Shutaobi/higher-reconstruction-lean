import D5ActualCechPulledOriginalProjectionGlobal
import D5ActualPrincipalPointwiseFramesAtlasIngress
import D5ActualCechZeroChartIndex
import D5ActualAtlasFiniteIntersectionTFiniteProjective

/-! Starting from the old specified j and p, pull its splitting
through the original relative unit and the already fixed global H⁰
comparison. The extra apparent principal-base localization hypotheses
of the gluing theorem are produced by pointwise frames on the very
same inverse charts. There is no arbitrary target p or target e₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {P : NativeActualCechLocalizedFaces U T}

theorem pulledOriginalProjection_of_pointwiseInverseCover
    (η : NativeActualRelativeSectionUnit g T T')
    (h : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection U s))
    (sq : ∀ s : Finset (Fin m), s.Nonempty →
      NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY)
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (cover : (⨆ i, U i) = ⊤)
    (V : Fin m → Y.Opens) (sameV : V = nativeActualInverseAtlas g U)
    (R : Fin m → CommRingCat.{u}) (κ : ∀ i, Spec (R i) ⟶ Y) [∀ i, IsOpenImmersion (κ i)]
    (same : ∀ i, V i = (κ i).opensRange)
    (point : ∀ i, NativeActualTPointwiseSplit T' (V i))
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (split : j ≫ p = 𝟙 (nativeStructureModule X)) (mark : p ≫ j = e₀) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    ∃ p' : T' ⟶ nativeStructureModule Y,
      η.pulledUnitInclusion j ≫ p' = 𝟙 (nativeStructureModule Y) ∧
      p' ≫ η.pulledUnitInclusion j = H.ringIso ((1 : A) ⊗ₜ[B] e₀) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  let ι (s : Intersection m 0) : Fin m := nativeActualCechZeroChartIndex s
  let R₀ (s : Intersection m 0) : CommRingCat.{u} := R (ι s)
  let k (s : Intersection m 0) : Spec (R₀ s) ⟶ Y := κ (ι s)
  letI : ∀ s, IsOpenImmersion (k s) := fun s => by dsimp [k]; infer_instance
  have realOpen (s : Intersection m 0) :
      nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s = (k s).opensRange := by
    rw [← sameV, nativeActualCechZeroOpen_eq_originalChart]
    exact same (ι s)
  have pt (s : Intersection m 0) : NativeActualTPointwiseSplit T' (k s).opensRange :=
    (same (ι s)) ▸ (point (ι s))
  have modLoc (b : Σ s : Intersection m 0, R₀ s) :
      NativeActualModuleLocalizes (k b.1).opensRange (nativeActualAtlasBasicOpen k b)
        (nativeActualChartBasicOpen_le (k b.1) b.2) T' (nativeActualAtlasBasicPowers k b) := by
    exact (nativeOriginalChartSectionLocalizations_of_pointwiseActualFrames
      (k b.1) T' (pt b.1)).modLoc b.2
  exact pulledOriginalProjector_exists_globalProjection η h sq H cover k realOpen modLoc j p e₀ split mark

#print axioms pulledOriginalProjection_of_pointwiseInverseCover
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
