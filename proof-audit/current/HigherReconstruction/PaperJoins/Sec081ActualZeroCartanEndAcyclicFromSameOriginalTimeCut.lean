import D5ActualWholeCentralSameOriginalCech
import D5ActualPublishedCentralAugmentedSameBundle
import D5ActualCechExactFromSlotSquares
import D5ActualCechOriginalHZeroAlgebra

/-! The two central bundles are the actual two restrictions of the same old U.
The same original time cut provides Vt's acyclic End row. Compare the literal
ordered signed End rows, rather than posit another central tilting bundle or
invoke nonflat base change of a perverse heart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000

theorem nativeActualAugmentedOfSameOriginalOtherPath81
    {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
    {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
    {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
    (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
    (a : B →+* chartRing (⊤ : Y.Opens))
    (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
    (cover : (⨆ i,L i)=⊤)
    (overlap : ∀ s t : Intersection m 0,NativeOriginalAtlasOverlapData V₁
      (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (other : nativeActualOriginalAugmentedRow Q a) :
    nativeActualOriginalAugmentedRow P a := by
  letI : Algebra B (End V₁) := nativeActualGlobalEndBaseAlgebra a V₁
  letI : Algebra B (End V₂) := nativeActualGlobalEndBaseAlgebra a V₂
  letI : ∀ s, Algebra B (NativeActualCechEndSlot L V₁ s) :=
    fun s => nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₁
  letI : ∀ s, Algebra B (NativeActualCechEndSlot L V₂ s) :=
    fun s => nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₂
  let d₁ (n : ℕ) := P.signedEndDelta a n
  let d₂ (n : ℕ) := Q.signedEndDelta a n
  let e (n : ℕ) := C.degreeLinear a n
  have invComm (n : ℕ) (x : Slots (NativeActualCechEndSlot L V₂) n) :
      (e (n+1)).symm (d₂ n x) = d₁ n ((e n).symm x) := by
    apply (e (n+1)).injective
    rw [LinearEquiv.apply_symm_apply]
    have z := C.degreeLinear_signed_commute a P Q n ((e n).symm x)
    change d₂ n (e n ((e n).symm x)) = e (n+1) (d₁ n ((e n).symm x)) at z
    rw [LinearEquiv.apply_symm_apply] at z
    exact z
  have exact₂ (n : ℕ) : Function.Exact (d₂ n) (d₂ (n+1)) := by
    cases n with
    | zero => exact other.one
    | succ n => exact other.higher n
  have exact₁ (n : ℕ) : Function.Exact (d₁ n) (d₁ (n+1)) :=
    actualCechExact_of_slot_squares (e n).symm (e (n+1)).symm (e (n+2)).symm
      (exact₂ n) (invComm n) (invComm (n+1))
  let j := nativeActualCechOriginalAugmentation V₁ L a
  have hzero := P.originalHZero_algebra_from_actual_cover a cover overlap
  obtain ⟨e₀,read⟩ := hzero.2
  have inj : Function.Injective j := by
    intro f g hfg
    apply e₀.injective
    apply Subtype.ext
    exact (read f).trans (hfg.trans (read g).symm)
  have zero : Function.Exact j.toLinearMap (d₁ 0) := by
    intro x
    exact (hzero.1 x).symm
  exact ⟨inj,zero,exact₁ 0,fun n => exact₁ (n+1)⟩

private theorem augmentedTransportBack81
    {Y : Scheme.{u}} {B : Type u} [CommRing B] {m : ℕ}
    {L L' : Fin m → Y.Opens} {V : Y.Modules}
    {Q : NativeActualCechLocalizedFaces L V}
    (a : B →+* chartRing (⊤ : Y.Opens))
    (h : L=L') (row : nativeActualOriginalAugmentedRow (h ▸ Q : NativeActualCechLocalizedFaces L' V) a) :
    nativeActualOriginalAugmentedRow Q a := by
  cases h
  exact row

variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a,NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))

include ft in
theorem originalActualCentralZeroEndAcyclicFromSameTimePath81
    (hη : ∀ (s : Finset (Fin 6)),s.Nonempty→P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (old : nativeActualOriginalAugmentedRow (nativeD5PublishedCompletedCechFaces K c i hi T fT)
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi))) :
    nativeActualOriginalAugmentedRow (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
      (nativeD5PublishedCentralGamma K c i hi) := by
  let a := nativeD5PublishedCentralGamma K c i hi
  let Q₀ := nativeD5PublishedCentralCechFaces K c i hi V₀ f₀
  let Qt := nativeD5PublishedCentralCechFaces K c i hi Vt ft
  have row := nativeD5PublishedCentralAugmented_from_same_completed K c i hi T Vt fT ft
    P.completedToCentral hη old
  have rowt : nativeActualOriginalAugmentedRow Qt a :=
    augmentedTransportBack81 a (nativeD5PublishedCentralOrderedAtlas_eq_inverse K c i hi) row
  exact nativeActualAugmentedOfSameOriginalOtherPath81 P.asCechComparison a Q₀ Qt
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀) rowt

#print axioms nativeActualAugmentedOfSameOriginalOtherPath81
#print axioms originalActualCentralZeroEndAcyclicFromSameTimePath81
end HigherReconstruction.D5ActualAffine
end
