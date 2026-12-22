import D5ActualOriginalGlobalSectionColumn
import D5ActualContractionGammaHomNaturality
import HigherReconstruction.D5GeoPush

/-! Bind the checked regular-pair comparison to the true action of a
sheaf endomorphism on the actual pushforward section module. The two
local geometric comparisons and reflexivity refer to this precise map
and sheaf; the global End equivalence is proved, not supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
universe u
variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}

theorem nativeActualCompletedGlobalEndPush_bijective
    (c : K) (π : X ⟶ Spec (CommRingCat.of (Local.BaseRing c)))
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 _)
    (refl :
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) T
      Module.IsReflexive (Local.BaseRing c) (End T))
    (read_y :
      let a := nativeActualContractionGammaHom π
      letI A : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : Module (Local.BaseRing c) (End T) := @Algebra.toModule _ _ _ _ A
      letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
        nativeActualGlobalSectionBaseModule a T
      let push := nativeActualGlobalEndPush a T
      Function.Bijective (RegularPair.localized (Local.dy c) push.toLinearMap))
    (read_z :
      let a := nativeActualContractionGammaHom π
      letI A : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : Module (Local.BaseRing c) (End T) := @Algebra.toModule _ _ _ _ A
      letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
        nativeActualGlobalSectionBaseModule a T
      let push := nativeActualGlobalEndPush a T
      Function.Surjective (RegularPair.localized (Local.dz c) push.toLinearMap)) :
    Function.Bijective (nativeActualGlobalEndPush (nativeActualContractionGammaHom π) T) := by
  let a := nativeActualContractionGammaHom π
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI : Module.IsReflexive (Local.BaseRing c) (End T) := refl
  exact (Local.pair c).push_bijective (nativeActualOriginalGlobalSectionColumn a p)
    (nativeActualOriginalGlobalSectionColumn_injective a p j split)
    (nativeActualGlobalEndPush a T) read_y read_z

#print axioms nativeActualCompletedGlobalEndPush_bijective
end HigherReconstruction.D5ActualAffine
end
