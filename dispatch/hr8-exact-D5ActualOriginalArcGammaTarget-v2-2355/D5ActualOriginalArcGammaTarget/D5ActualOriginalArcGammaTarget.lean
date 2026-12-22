import D5ActualContractionGammaTargetTransfer
import HROriginalKMArcTargetTensorIso

/-! Apply the actual Γ transfer to the original K–M wire→affine arc
contraction. The scalar maps are the manuscript Cartan/disk maps,
not independently assigned arrows into Γ, and the scheme square remains
the literal original one. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcGammaTarget
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcTargetTensorIso
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

abbrev originalWireGammaCartan
    (π : X ⟶ Spec (CommRingCat.of W₀)) : B₀ →+* chartRing (⊤ : X.Opens) :=
  (nativeActualContractionGammaHom π).comp (originalBToSurface K)

abbrev originalArcGammaDisk (c : K)
    (π' : Y ⟶ Spec (CommRingCat.of (Surface c))) : Base K →+* chartRing (⊤ : Y.Opens) :=
  (nativeActualContractionGammaHom π').comp (affineArcFromDisk c)

theorem originalArcContraction_appTop_isIso_ofGammaTensor
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c))) (g : Y ⟶ X)
    (actualSquare : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (oldTop : IsIso π.appTop)
    (sections :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      letI : Algebra (Base K) RY := (originalArcGammaDisk c π').toAlgebra
      (Base K ⊗[B₀] RX) ≃ₐ[Base K] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ RX := (originalWireGammaCartan π).toAlgebra
      ∀ x : RX, sections ((1 : Base K) ⊗ₜ[B₀] x) = g.appTop.hom x) :
    IsIso π'.appTop := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra (Base K) (Y.presheaf.obj (op (⊤ : Y.Opens))) := (originalArcGammaDisk c π').toAlgebra
  let target : (Base K ⊗[B₀] W₀) ≃ₐ[Base K] Surface c :=
    { originalArcTargetTensorEquiv c i hi with commutes' := originalArcTargetTensorEquiv_from_disk c i hi }
  have targetReads (r : W₀) : target ((1 : Base K) ⊗ₜ[B₀] r) = wireToAffineArc c i hi r :=
    originalArcTargetTensorEquiv_from_wire c i hi r
  obtain ⟨e, eRead⟩ := nativeActualContractionGamma_targetTensorTransfer π π' g
    (CommRingCat.ofHom (wireToAffineArc c i hi)) actualSquare oldTop
    (originalBToSurface K) (affineArcFromDisk c)
    (originalWireGammaCartan π) (originalArcGammaDisk c π')
    (fun _ => rfl) (fun _ => rfl) target targetReads sections reads
  exact nativeActualContraction_appTop_isIso_ofGammaRingEquiv π' e.toRingEquiv eRead

#print axioms originalArcContraction_appTop_isIso_ofGammaTensor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcGammaTarget
end
