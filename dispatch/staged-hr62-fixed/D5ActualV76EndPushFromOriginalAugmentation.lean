import HigherReconstruction.D5GeoCompletedChartPushed
import D5ActualContractionFreeCoordinatePush

/-! Apply the manuscript's actual regular-pair/duality End-push
theorem to the genuine global section evaluation and its exact
augmentation range. The two local isomorphism inputs still refer
to this very map. One cannot replace the completed contraction
or assume a merely abstract End algebra on either side. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open AlgebraicGeometry CategoryTheory
open GenericDoubleRoot Singular Cech
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (c : K)
local notation "R₀" => Local.BaseRing c
variable {E : Type u} [Ring E] [Algebra R₀ E]
variable {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R₀ (N n)]
variable {d₀ : E →ₗ[R₀] N 0} {d : ∀ n, N n →ₗ[R₀] N (n+1)}

set_option maxHeartbeats 550000 in
theorem originalActualEndPush_bijective_via_marked_augmentation
    (π : X ⟶ Spec (CommRingCat.of R₀)) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    let a := nativeActualContractionGammaHom π
    letI : Module R₀ (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a T
    ∀ (i : End T →ₐ[R₀] E) (inj : Function.Injective i) (_finite : Module.Finite R₀ i.range)
      (_ac : Augmented (M := N) i.toLinearMap d₀ d)
      {F : Trace.Frame R₀ E} {H : ∀ n, Trace.Frame R₀ (N n)} {Ext : ℕ → Type*}
      (_du : Nonempty (Trace.ProperDuality F H i.range Ext d₀ d))
      (_off : let push := nativeActualContractionFreeCoordinatePush π topIso j p split
              let e := AlgEquiv.ofInjective i inj
              Zariski.Off c (push.comp e.symm.toAlgHom).toLinearMap),
      Function.Bijective (nativeActualGlobalEndPush a T) := by
  let a := nativeActualContractionGammaHom π
  letI : Module R₀ (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a T
  let S := nativeActualContractionGlobalFreeSplit π topIso j p split
  dsimp only
  intro i inj finite ac F H Ext du off
  letI : Module.Finite R₀ i.range := finite
  let e := AlgEquiv.ofInjective i inj
  let push := nativeActualContractionFreeCoordinatePush π topIso j p split
  let column := nativeActualContractionFreeCoordinateColumn π topIso j p split
  let u := push.comp e.symm.toAlgHom
  let J := e.toLinearEquiv.toLinearMap.comp column
  have reads (x : R₀ × LinearMap.ker S.proj) : u (J x) (1,0) = x := by
    change push (e.symm (e (column x))) (1,0) = x
    rw [e.symm_apply_apply]
    exact nativeActualContractionFreeCoordinateColumn_reads π topIso j p split x
  have rangeBij := pushed_on_original i ac du u J reads off
  have same : u.comp i.rangeRestrict = push := by
    apply AlgHom.ext
    intro x
    change push (e.symm (e x)) = push x
    rw [e.symm_apply_apply]
  rw [same] at rangeBij
  constructor
  · intro x y h
    apply rangeBij.1
    exact congrArg S.endCoordinates h
  · intro y
    obtain ⟨x, hx⟩ := rangeBij.2 (S.endCoordinates y)
    exact ⟨x, S.endCoordinates.injective hx⟩

#print axioms originalActualEndPush_bijective_via_marked_augmentation
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
end
