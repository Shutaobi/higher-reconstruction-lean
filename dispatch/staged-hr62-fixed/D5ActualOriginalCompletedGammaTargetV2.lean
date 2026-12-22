import D5ActualContractionGammaTargetTransfer
import HROriginalKMCompletedTargetTensorIso

/-! The completion takes the affine arc target itself as its base;
neither the disk nor an isomorphic substitute for that contraction may
be used. The new true appTop follows from the old appTop and the actual
marked Γ tensor comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedGammaTarget
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMCompletedTargetTensorIso
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {X Y : Scheme.{u}}
variable (c : K)

theorem originalCompletedContraction_appTop_isIso_ofGammaTensor
    (π : X ⟶ Spec (CommRingCat.of (Surface c)))
    (π' : Y ⟶ Spec (CommRingCat.of (Local.BaseRing c))) (g : Y ⟶ X)
    (actualSquare : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (morphism c)))
    (oldTop : IsIso π.appTop)
    (sections :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      let RY : CommRingCat.{u} := Y.presheaf.obj (op (⊤ : Y.Opens))
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) RX := (nativeActualContractionGammaHom π).toAlgebra
      letI : Algebra (Local.BaseRing c) RY := (nativeActualContractionGammaHom π').toAlgebra
      (Local.BaseRing c ⊗[Surface c] RX) ≃ₐ[Local.BaseRing c] RY)
    (reads :
      let RX : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) RX := (nativeActualContractionGammaHom π).toAlgebra
      ∀ x : RX, sections ((1 : Local.BaseRing c) ⊗ₜ[Surface c] x) = g.appTop.hom x) :
    IsIso π'.appTop := by
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Surface c) (Surface c) := (RingHom.id (Surface c)).toAlgebra
  letI : Algebra (Local.BaseRing c) (Local.BaseRing c) := (RingHom.id (Local.BaseRing c)).toAlgebra
  letI : Algebra (Local.BaseRing c) (Y.presheaf.obj (op (⊤ : Y.Opens))) :=
    (nativeActualContractionGammaHom π').toAlgebra
  let target : (Local.BaseRing c ⊗[Surface c] Surface c) ≃ₐ[Local.BaseRing c] Local.BaseRing c :=
    { completedTargetTensorEquiv c with commutes' := completedTargetTensorEquiv_reads_completion c }
  have targetReads (r : Surface c) :
      target ((1 : Local.BaseRing c) ⊗ₜ[Surface c] r) = morphism c r :=
    completedTargetTensorEquiv_reads_arc_target c r
  obtain ⟨e, eRead⟩ := nativeActualContractionGamma_targetTensorTransfer π π' g
    (CommRingCat.ofHom (morphism c)) actualSquare oldTop
    (RingHom.id (Surface c)) (RingHom.id (Local.BaseRing c))
    (nativeActualContractionGammaHom π) (nativeActualContractionGammaHom π')
    (fun _ => rfl) (fun _ => rfl) target targetReads sections reads
  exact nativeActualContraction_appTop_isIso_ofGammaRingEquiv π' e.toRingEquiv eRead

#print axioms originalCompletedContraction_appTop_isIso_ofGammaTensor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMCompletedGammaTarget
end
