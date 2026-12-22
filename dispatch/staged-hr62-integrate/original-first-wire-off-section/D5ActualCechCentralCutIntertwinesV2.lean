import D5ActualCechCentralCutProjector
import D5ActualChartOuterBaseEndSectionRead

/-! The read of an actual same-bundle central time cut implies
intertwining on each original affine singleton.  This direction does
not assume a second choice of split or a prescribed target mark. -/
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

theorem actualTimeCutEndMap_intertwines_originalSection
    (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T) (red : End T → End T')
    (readRed :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      letI : ∀ s, Algebra B (E s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
      ∀ f, nativeActualCechOriginalAugmentation T' V aY (red f) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T U aX f))
    (s : Intersection m 0) (f : End T) (x : chartSections (nativeActualCechZeroOpen U s) T) :
    let W := nativeActualCechZeroOpen U s
    let PU := C.pullSection s.val (orderedCechIntersection_nonempty s)
    evalLinear (g ⁻¹ᵁ W) T' (red f) (PU.sections x) =
      PU.sections (evalLinear W T f x) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : ∀ s, Algebra B (E s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Algebra A (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection V s) T'
  letI : ∀ s, Algebra B (F s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra (aY.comp (algebraMap B A)) (nativeAtlasFiniteIntersection V s) T'
  let hs := orderedCechIntersection_nonempty s
  let W := nativeActualCechZeroOpen U s
  letI : Algebra A (NativeActualEndOnOpen T' (g ⁻¹ᵁ nativeAtlasFiniteIntersection U s.val)) :=
    nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ nativeAtlasFiniteIntersection U s.val) T'
  let PU := C.pullSection s.val hs
  let h := nativeAtlasFiniteIntersection_preimage g U s.val
  let pulled := PU.actualOuterEndPullbackAlg (C.pullRing s.val hs)
    (P.fin s.val hs) (P.proj s.val hs) ((1 : A) ⊗ₜ[B] evalLinear W T f)
  have k := congrFun (readRed f).symm s
  rw [C.actualTimeCutZeroAlgHom_read, C.compareZeroAlgebra_tmul P] at k
  have k' : nativeActualEndOpenAlgebraCongr aY T' h pulled =
      evalLinear (nativeActualCechZeroOpen V s) T' (red f) := k
  have eq : pulled = evalLinear (g ⁻¹ᵁ W) T' (red f) :=
    (nativeActualEndOpenAlgebraCongr aY T' h).injective
      (k'.trans (nativeActualEndOpenAlgebraCongr_eval aY T' h (red f)).symm)
  change evalLinear (g ⁻¹ᵁ W) T' (red f) (PU.sections x) = PU.sections (evalLinear W T f x)
  rw [← eq]
  exact PU.actualOuterEndPullbackAlg_tmul_one_reads_section (C.pullRing s.val hs)
    (P.fin s.val hs) (P.proj s.val hs) (evalLinear W T f) x

#print axioms actualTimeCutEndMap_intertwines_originalSection
end HigherReconstruction.D5ActualAffine.NativeActualCechPullbackData
end
