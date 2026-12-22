import D5ActualOriginalArcNonemptyEndFace

/-! Assemble the genuine same-index arc Čech faces over Surface(c).
Their composition is inherited from the very same old actual face
maps, through the specified one tensor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {m : ℕ}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

def actualOriginalArcNonemptyEndRestrictions
    (c i : K) (hi : i ^ 2 = -1) (π : X ⟶ Spec (CommRingCat.of W₀))
    {U : Fin m → X.Opens} {T : X.Modules} (P : NativeActualCechLocalizedFaces U T) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
    letI : ∀ v, Algebra (Surface c) (Base K ⊗[B₀] NativeActualCechEndSlot U T v) := fun v =>
      actualOriginalArcOpenEndSurfaceAlgebra c i hi π (nativeAtlasFiniteIntersection U v) T
    NonemptyStrictRestrictions (B:=Surface c) (E:=fun v => Base K ⊗[B₀] NativeActualCechEndSlot U T v) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
  letI : ∀ v, Algebra (Surface c) (Base K ⊗[B₀] NativeActualCechEndSlot U T v) := fun v =>
    actualOriginalArcOpenEndSurfaceAlgebra c i hi π (nativeAtlasFiniteIntersection U v) T
  let P₀ := P.nonemptyRestrictions (originalWireGammaCartan π)
  refine { restrict := fun {_ _} hs h => actualOriginalArcNonemptyEndFace c i hi π P hs h, trans := ?_ }
  intro s t u hs ht h₁ h₂ x
  let f := P₀.restrict hs h₁
  let g := P₀.restrict ht h₂
  let h := P₀.restrict hs (h₁.trans h₂)
  have comp : g.comp f = h := by
    apply LinearMap.ext
    intro y
    exact P₀.trans hs ht h₁ h₂ y
  change ((g.baseChange (Base K)).comp (f.baseChange (Base K))) x = h.baseChange (Base K) x
  rw [← LinearMap.baseChange_comp, comp]

theorem actualOriginalArcNonemptyEndRestrictions_reads
    (c i : K) (hi : i ^ 2 = -1) (π : X ⟶ Spec (CommRingCat.of W₀))
    {U : Fin m → X.Opens} {T : X.Modules} (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
    letI : ∀ v, Algebra (Surface c) (Base K ⊗[B₀] NativeActualCechEndSlot U T v) := fun v =>
      actualOriginalArcOpenEndSurfaceAlgebra c i hi π (nativeAtlasFiniteIntersection U v) T
    ∀ x : Base K ⊗[B₀] NativeActualCechEndSlot U T s,
      (actualOriginalArcNonemptyEndRestrictions c i hi π P).restrict hs h x =
        ((P.nonemptyRestrictions (originalWireGammaCartan π)).restrict hs h).baseChange (Base K) x :=
  fun _ => rfl

#print axioms actualOriginalArcNonemptyEndRestrictions
#print axioms actualOriginalArcNonemptyEndRestrictions_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
