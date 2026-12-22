import D5ActualOriginalArcGammaSurfaceUpgrade
import D5ActualOriginalCompletedGammaTarget
import D5ActualTwoStageEndOverContraction

/-! Both genuine global-sections comparisons, in the exact order and
with the actual intermediate affine contraction as second base. The
old section reads back along the composite of the two actual scheme maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedGammaTarget
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open HROriginalKMArcGammaOverSurface HROriginalKMCompletedTargetTensorIso
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {X Y Z : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K
local notation "RX" => X.presheaf.obj (op (⊤ : X.Opens))
local notation "RY" => Y.presheaf.obj (op (⊤ : Y.Opens))
local notation "RZ" => Z.presheaf.obj (op (⊤ : Z.Opens))

theorem actualOriginalCompletedGammaTensor_exists
    (c i : K) (hi : i ^ 2 = -1)
    (π₀ : X ⟶ Spec (CommRingCat.of W₀))
    (π₁ : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (π₂ : Z ⟶ Spec (CommRingCat.of (Local.BaseRing c)))
    (g : Y ⟶ X) (k : Z ⟶ Y)
    (square : g ≫ π₀ = π₁ ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (first :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π₀).toAlgebra
      letI : Algebra (Base K) RY := (originalArcGammaDisk c π₁).toAlgebra
      (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (firstReads :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π₀).toAlgebra
      ∀ x : RX, first ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x)
    (second :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π₁).toAlgebra
      letI : Algebra (Local.BaseRing c) RZ := (nativeActualContractionGammaHom π₂).toAlgebra
      (Local.BaseRing c ⊗[Surface c] RY) ≃ₐ[Local.BaseRing c] RZ)
    (secondReads :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π₁).toAlgebra
      ∀ y : RY, second ((1 : Local.BaseRing c) ⊗ₜ[Surface c] y) = k.appTop.hom y) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ RX := (originalWireGammaCartan π₀).toAlgebra
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    letI : Algebra (Surface c) (Base K ⊗[B₀] RX) :=
      actualOriginalArcTensorGammaSurfaceAlgebra c i hi π₀ π₁ g square first firstReads
    letI : Algebra (Local.BaseRing c) RZ := (nativeActualContractionGammaHom π₂).toAlgebra
    ∃ E : (Local.BaseRing c ⊗[Surface c] (Base K ⊗[B₀] RX)) ≃ₐ[Local.BaseRing c] RZ,
      ∀ x : RX, E ((1 : Local.BaseRing c) ⊗ₜ[Surface c] ((1 : Base K) ⊗ₜ[B₀] x)) =
        (k ≫ g).appTop.hom x := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ RX := (originalWireGammaCartan π₀).toAlgebra
  letI : Algebra (Base K) RY := (originalArcGammaDisk c π₁).toAlgebra
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π₁).toAlgebra
  letI : Algebra (Local.BaseRing c) RZ := (nativeActualContractionGammaHom π₂).toAlgebra
  letI : Algebra (Surface c) (Base K ⊗[B₀] RX) :=
    actualOriginalArcTensorGammaSurfaceAlgebra c i hi π₀ π₁ g square first firstReads
  let firstD : (Base K ⊗[B₀] RX) ≃ₐ[Surface c] RY :=
    actualOriginalArcGammaEquiv_overSurface c i hi π₀ π₁ g square first firstReads
  refine ⟨nativeActualTwoStageEndOverContraction firstD second, ?_⟩
  intro x
  have hfirst : firstD ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x :=
    (actualOriginalArcGammaEquiv_overSurface_reads c i hi π₀ π₁ g square first firstReads
      ((1 : Base K) ⊗ₜ[B₀] x)).trans (firstReads x)
  rw [nativeActualTwoStageEndOverContraction_tmul, hfirst, secondReads]
  change (g.appTop ≫ k.appTop).hom x = (k ≫ g).appTop.hom x
  exact congrArg (fun f : RX ⟶ RZ => f.hom x) (Scheme.comp_appTop k g).symm

#print axioms actualOriginalCompletedGammaTensor_exists
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedGammaTarget
end
