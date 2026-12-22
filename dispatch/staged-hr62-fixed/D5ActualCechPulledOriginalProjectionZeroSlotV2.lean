import D5ActualCechPulledOriginalProjectorSlot
import D5ActualScalarMapOpenEqualityTransport

/-! The actual inverse singleton does not require an externally chosen
p' or e': the affine pull of p is transported across its literal open
equality, while e' is fixed by the actual H⁰ map. -/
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

def pulledOriginalProjectionOnZeroSlot (p : T ⟶ nativeStructureModule X) (s : Intersection m 0) :
    let V := nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s
    chartSections V T' →ₗ[Y.presheaf.obj (op V)] Y.presheaf.obj (op V) :=
  nativeActualScalarMapOpenCongr (nativeAtlasFiniteIntersection_preimage g U s.val)
    (η.pulledProjectionOnAffine (nativeActualCechZeroOpen U s) (h s.val (orderedCechIntersection_nonempty s)) p)

theorem pulledOriginalProjectionOnZeroSlot_splitOne
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (s : Intersection m 0) :
    let V := nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s
    pulledOriginalProjectionOnZeroSlot η h p s
      ((η.pulledUnitInclusion j).val.app (op V) (1 : chartRing V)) = 1 :=
  nativeActualScalarMapOpenCongr_splitOne (nativeAtlasFiniteIntersection_preimage g U s.val)
    (η.pulledUnitInclusion j) _
    (η.pulledProjectionOnAffine_normalizes_original_unit (nativeActualCechZeroOpen U s)
      (h s.val (orderedCechIntersection_nonempty s)) j p split)

theorem pulledOriginalProjectionOnZeroSlot_mark
    (H : NativeActualGlobalHZeroWithRead (NativeActualCechPullbackData.ofAffineUnit η h sq) P)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (e₀ : End T) (mark : p ≫ j = e₀) (s : Intersection m 0) :
    let V := nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    ∀ y : chartSections V T',
      (η.pulledUnitInclusion j).val.app (op V) (pulledOriginalProjectionOnZeroSlot η h p s y) =
        evalLinear V T' (H.ringIso ((1 : A) ⊗ₜ[B] e₀)) y := by
  let W := nativeActualCechZeroOpen U s
  let V := nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s
  let same : g ⁻¹ᵁ W = V := nativeAtlasFiniteIntersection_preimage g U s.val
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (NativeActualEndOnOpen T' (g ⁻¹ᵁ W)) :=
    nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ W) T'
  letI : Algebra A (NativeActualEndOnOpen T' V) := nativeActualEndOnOpenBaseAlgebra aY V T'
  let e' : End T' := H.ringIso ((1 : A) ⊗ₜ[B] e₀)
  let q := η.pulledProjectionOnAffine W (h s.val (orderedCechIntersection_nonempty s)) p
  have hp : ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ W))).hom.comp q = evalLinear (g ⁻¹ᵁ W) T' e' := by
    apply (nativeActualEndOpenAlgebraCongr aY T' same).injective
    exact (pulledOriginalProjector_reads_actual_slot η h sq H j p e₀ mark s).symm.trans
      (nativeActualEndOpenAlgebraCongr_eval aY T' same e').symm
  change ∀ y : chartSections V T', (η.pulledUnitInclusion j).val.app (op V)
    (nativeActualScalarMapOpenCongr same q y) = evalLinear V T' e' y
  exact nativeActualScalarMapOpenCongr_mark same (η.pulledUnitInclusion j) e' q hp

#print axioms pulledOriginalProjectionOnZeroSlot_splitOne
#print axioms pulledOriginalProjectionOnZeroSlot_mark
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
