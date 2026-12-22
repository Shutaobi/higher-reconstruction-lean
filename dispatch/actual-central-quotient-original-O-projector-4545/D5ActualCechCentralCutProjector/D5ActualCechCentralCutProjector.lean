import D5ActualCechSameCoverZeroCutAlgebra
import D5ActualCechTargetAugmentationExact
import D5ActualChartOuterBaseEndMarked

/-! The actual restriction at t=0 sends the same marked projector
to the chosen pulled-back projector. This is a naturality statement
about the supplied j/p splitting, not merely an unmarked algebra
isomorphism or a rank assertion. No flatness of the central cut is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens}
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}
local notation "V" => nativeActualInverseAtlas g U
local notation "E" => NativeActualCechEndSlot U T
local notation "F" => NativeActualCechEndSlot V T'

variable (C : NativeActualCechPullbackData g U T T' aX aY) (P : NativeActualCechLocalizedFaces U T)
variable (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
variable (j' : nativeStructureModule Y ⟶ T') (p' : T' ⟶ nativeStructureModule Y) (e₀' : T' ⟶ T')
variable (mark : p ≫ j = e₀) (mark' : p' ≫ j' = e₀')
variable (readJ : ∀ (s : Intersection m 0) (r : chartRing (nativeActualCechZeroOpen U s)),
    let W := nativeActualCechZeroOpen U s
    let PU := C.pullSection s.val (orderedCechIntersection_nonempty s)
    j'.val.app (op (g ⁻¹ᵁ W)) ((g.app W).hom r) = PU.sections (j.val.app (op W) r))
variable (readP : ∀ (s : Intersection m 0) (x : chartSections (nativeActualCechZeroOpen U s) T),
    let W := nativeActualCechZeroOpen U s
    let PU := C.pullSection s.val (orderedCechIntersection_nonempty s)
    p'.val.app (op (g ⁻¹ᵁ W)) (PU.sections x) = (g.app W).hom (p.val.app (op W) x))

include mark mark' readJ readP in
theorem actualTimeCutZeroAlgHom_reads_originalProjector :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    letI : ∀ s, Algebra B (E s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U aX e₀) =
      nativeActualCechOriginalAugmentation T' V aY e₀' := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection V s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection V s) T'
  rw [C.actualTimeCutZeroAlgHom_read]
  funext s
  rw [C.compareZeroAlgebra_tmul P]
  let hs := orderedCechIntersection_nonempty s
  let W := nativeActualCechZeroOpen U s
  let h := nativeAtlasFiniteIntersection_preimage g U s.val
  change nativeActualEndOpenAlgebraCongr aY T' h
    ((C.pullSection s.val hs).actualOuterEndPullbackAlg (C.pullRing s.val hs)
      (P.fin s.val hs) (P.proj s.val hs) ((1 : A) ⊗ₜ[B] evalLinear W T e₀)) = _
  rw [(C.pullSection s.val hs).actualOuterEndPullbackAlg_on_markedProjector
    (C.pullRing s.val hs) (P.fin s.val hs) (P.proj s.val hs) j p e₀ j' p' e₀' mark mark' (readJ s) (readP s)]
  exact nativeActualEndOpenAlgebraCongr_eval aY T' h _

include mark mark' readJ readP in
theorem actualTimeCutEndMap_reads_originalProjector
    (Q : NativeActualCechLocalizedFaces V T')
    (cover : (⨆ a, V a) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T' (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (red : End T → End T')
    (readRed :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      letI : ∀ s, Algebra B (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ x, nativeActualCechOriginalAugmentation T' V aY (red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U aX x)) :
    red e₀ = e₀' := by
  apply (Q.actualTargetAugmentation_exact_zero (B := B) aY cover overlap).1
  exact (readRed e₀).trans (C.actualTimeCutZeroAlgHom_reads_originalProjector
    P j p e₀ j' p' e₀' mark mark' readJ readP)

#print axioms actualTimeCutZeroAlgHom_reads_originalProjector
#print axioms actualTimeCutEndMap_reads_originalProjector
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
