import HigherReconstruction.D5GeoCompletedChartPushed
import D5ActualContractionAugmentationRangePush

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
variable {K : Type u} [Field K] {X : Scheme.{u}}

set_option maxHeartbeats 550000 in
theorem originalActualEndPush_bijective_via_marked_augmentation
    (c : K) [CharZero K]
    {E : Type u} [Ring E] [Algebra (Local.BaseRing c) E]
    {N : ℕ → Type u} [∀ n : ℕ, AddCommGroup (N n)]
    [∀ n : ℕ, Module (Local.BaseRing c) (N n)]
    {d₀ : E →ₗ[Local.BaseRing c] N 0}
    {d : ∀ n : ℕ, N n →ₗ[Local.BaseRing c] N (n+1)}
    (π : X ⟶ Spec (CommRingCat.of (Local.BaseRing c))) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _) :
    let a := nativeActualContractionGammaHom π
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    ∀ (i : End T →ₐ[(Local.BaseRing c)] E) (inj : Function.Injective i) (_finite : Module.Finite (Local.BaseRing c) i.range)
      (_ac : Augmented (M := N) i.toLinearMap d₀ d)
      {F : Trace.Frame (Local.BaseRing c) E} {H : ∀ n, Trace.Frame (Local.BaseRing c) (N n)} {Ext : ℕ → Type*}
      (_du : Nonempty (Trace.ProperDuality (R := Local.BaseRing c) (M := N)
        F H (↥i.range) Ext d₀ d))
      (_off :
        let S := nativeActualContractionGlobalFreeSplit π topIso j p split
        Zariski.Off (X := ↥i.range)
          (Y := Module.End (Local.BaseRing c) (Local.BaseRing c × LinearMap.ker S.proj)) c
          (nativeActualContractionAugmentationRangePush π topIso j p split i inj).toLinearMap),
      Function.Bijective (nativeActualGlobalEndPush a T) := by
  let a := nativeActualContractionGammaHom π
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) := nativeActualGlobalSectionBaseModule a T
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  let S := nativeActualContractionGlobalFreeSplit π topIso j p split
  dsimp only
  intro i inj finite ac F H Ext du off
  letI : Module.Finite (Local.BaseRing c) i.range := finite
  let e := AlgEquiv.ofInjective i inj
  let push := nativeActualContractionFreeCoordinatePush π topIso j p split
  let column := nativeActualContractionFreeCoordinateColumn π topIso j p split
  let u : (↥i.range) →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × LinearMap.ker S.proj) :=
    nativeActualContractionAugmentationRangePush π topIso j p split i inj
  let J : (Local.BaseRing c × LinearMap.ker S.proj) →ₗ[Local.BaseRing c] (↥i.range) :=
    e.toLinearEquiv.toLinearMap.comp column
  have reads (x : (Local.BaseRing c) × LinearMap.ker S.proj) : u (J x) (1,0) = x := by
    change push (e.symm (e (column x))) (1,0) = x
    rw [e.symm_apply_apply]
    exact nativeActualContractionFreeCoordinateColumn_reads π topIso j p split x
  have rangeBij : Function.Bijective (u.comp i.rangeRestrict) :=
    pushed_on_original (c := c) (Γ := End T) (E := E) (N := N)
      (M := ↥(LinearMap.ker S.proj)) (F := F) (H := H) (Ext := Ext) i ac du u J reads off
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
