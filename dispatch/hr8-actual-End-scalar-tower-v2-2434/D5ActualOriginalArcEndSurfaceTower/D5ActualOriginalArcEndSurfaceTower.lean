import D5ActualOriginalArcEndSurfaceUpgrade

/-! The same disk action with the standard quotient and tensor SMul dictionaries used by V76. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K
theorem actualOriginalArcTensorEndSurface_tower
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (T : X.Modules) (T' : Y.Modules)
    (F : letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
         letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
         (Base K ⊗[B₀] End T) ≃ₐ[Base K] End T')
    (oldReads :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
      ∀ r : chartRing (⊤ : X.Opens),
        F ((1 : Base K) ⊗ₜ[B₀] nativeActualGlobalEnd_scalarRingHom T r) =
          nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r)) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
      actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
    IsScalarTower (Base K) (Surface c) (Base K ⊗[B₀] End T) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
    actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
  let α : Surface c →+* (Base K ⊗[B₀] End T) := by
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    exact (actualOriginalArcTensorEndCenter c i hi π T).toRingHom
  constructor
  intro b s x
  change α (b • s) * x = b • (α s * x)
  have hDisk : b • s = affineArcFromDisk c b * s := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective s
    change Ideal.Quotient.mk (equation c) (b • q) =
      Ideal.Quotient.mk (equation c) (MvPolynomial.C b) * Ideal.Quotient.mk (equation c) q
    rw [show b • q = (MvPolynomial.C b : Poly K) * q from Algebra.smul_def b q, map_mul]
  have hScalar : α (affineArcFromDisk c b) = algebraMap (Base K) (Base K ⊗[B₀] End T) b := by
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    exact (actualOriginalArcTensorEndCenter c i hi π T).commutes b
  have hTensor (z : Base K ⊗[B₀] End T) :
      (algebraMap (Base K) (Base K ⊗[B₀] End T) b) * z = b • z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [mul_zero, smul_zero]
    | add x y hx hy => rw [mul_add, smul_add, hx, hy]
    | tmul a n =>
      change ((b ⊗ₜ[B₀] (1 : End T)) * (a ⊗ₜ[B₀] n)) = b • (a ⊗ₜ[B₀] n)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
  rw [hDisk, map_mul, hScalar, mul_assoc, hTensor]

#print axioms actualOriginalArcTensorEndSurface_tower
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
