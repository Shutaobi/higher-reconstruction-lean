import D5ActualOriginalArcEndScalar
import D5ActualCentralReadAlgebraUpgrade

/-! The first actual Γ algebra comparison is linear over the affine
arc contraction Surface(c), not just over its disk. The upgraded source
scalar comes through the true wire/disk target tensor and original π,
while on the target it is the actual contraction's Γ map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcGammaOverSurface
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget HROriginalKMArcEndScalar
open HROriginalKMArcTargetTensorIso
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

def originalWireGammaScalarHom (π : X ⟶ Spec (CommRingCat.of W₀)) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
    W₀ →ₐ[B₀] RX := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
  exact { nativeActualContractionGammaHom π with commutes' := fun _ => rfl }

def originalArcGammaScalarHom_overDisk (c : K) (π' : Y ⟶ Spec (CommRingCat.of (Surface c))) :
    let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
    Surface c →ₐ[Base K] RY := by
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
  exact { nativeActualContractionGammaHom π' with commutes' := fun _ => rfl }

def actualOriginalArcTensorGammaCenter (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    Surface c →ₐ[Base K] (Base K ⊗[B₀] RX) := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  exact nativeActualRelativeTensorCenter (originalArcTargetEquiv_overDisk c i hi) (originalWireGammaScalarHom π)

theorem actualOriginalArcTensorGammaCenter_reads
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (G : let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
         let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
         letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
         letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
         (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      ∀ x : RX, G ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x)
    (d : Surface c) :
    G (actualOriginalArcTensorGammaCenter c i hi π d) = nativeActualContractionGammaHom π' d := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
  letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  let target := originalArcTargetEquiv_overDisk c i hi
  let old := originalWireGammaScalarHom π
  let actual := originalArcGammaScalarHom_overDisk c π'
  have gen (w : W₀) :
      G ((1 : Base K) ⊗ₜ[B₀] old w) = actual (target ((1 : Base K) ⊗ₜ[B₀] w)) := by
    have h : target ((1 : Base K) ⊗ₜ[B₀] w) = wireToAffineArc c i hi w :=
      originalArcTargetTensorEquiv_from_wire c i hi w
    rw [h]
    exact (reads (nativeActualContractionGammaHom π w)).trans
      (nativeActualContractionGammaHom_natural π π' g (CommRingCat.ofHom (wireToAffineArc c i hi)) square w)
  exact nativeActualRelativeTensorCenter_reads target old G actual gen d

def actualOriginalArcTensorGammaSurfaceAlgebra
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (G : let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
         let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
         letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
         letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
         (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      ∀ x : RX, G ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
    Algebra (Surface c) (Base K ⊗[B₀] RX) := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
  letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π').toAlgebra
  exact nativeActualAlgebraFromCentralRead G.toRingEquiv (actualOriginalArcTensorGammaCenter c i hi π).toRingHom
    (actualOriginalArcTensorGammaCenter_reads c i hi π π' g square G reads)

def actualOriginalArcGammaEquiv_overSurface
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (G : let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
         let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
         letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
         letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
         (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      ∀ x : RX, G ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
    letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π').toAlgebra
    letI : Algebra (Surface c) (Base K ⊗[B₀] RX) :=
      actualOriginalArcTensorGammaSurfaceAlgebra c i hi π π' g square G reads
    (Base K ⊗[B₀] RX) ≃ₐ[Surface c] RY := by
  let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
  letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra (Surface c) RY := (nativeActualContractionGammaHom π').toAlgebra
  exact nativeActualCentralReadAlgEquiv G.toRingEquiv (actualOriginalArcTensorGammaCenter c i hi π).toRingHom
    (actualOriginalArcTensorGammaCenter_reads c i hi π π' g square G reads)

theorem actualOriginalArcGammaEquiv_overSurface_reads
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (G : let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
         let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
         letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
         letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
         (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      ∀ x : RX, G ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x) :
    let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
    ∀ z : Base K ⊗[B₀] RX, actualOriginalArcGammaEquiv_overSurface c i hi π π' g square G reads z = G z := fun _ => rfl

#print axioms actualOriginalArcTensorGammaCenter_reads
#print axioms actualOriginalArcTensorGammaSurfaceAlgebra
#print axioms actualOriginalArcGammaEquiv_overSurface_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcGammaOverSurface
end
