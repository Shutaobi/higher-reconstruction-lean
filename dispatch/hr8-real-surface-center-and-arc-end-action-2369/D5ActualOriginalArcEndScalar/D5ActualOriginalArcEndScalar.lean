import D5ActualOriginalArcGammaTarget
import D5ActualRelativeTensorCenter
import D5ActualGlobalEndAlgebraScalar

/-! The first End comparison is over the disk, but its tensor acquires
the actual affine arc target's central action through the original
wire-to-arc target tensor. Its readback is multiplication by the same
Γ(O) section of the actual arc contraction, not an extra scalar
identification. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcTargetTensorIso HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

def originalWireEndScalar
    (π : X ⟶ Spec (CommRingCat.of W₀)) (T : X.Modules) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    W₀ →ₐ[B₀] End T := by
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  exact { ((nativeActualGlobalEnd_scalarRingHom T).comp (nativeActualContractionGammaHom π)) with
    commutes' := fun _ => rfl }

def originalArcEndScalar_overDisk (c : K)
    (π' : Y ⟶ Spec (CommRingCat.of (Surface c))) (T' : Y.Modules) :
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
    Surface c →ₐ[Base K] End T' := by
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
  exact { ((nativeActualGlobalEnd_scalarRingHom T').comp (nativeActualContractionGammaHom π')) with
    commutes' := fun _ => rfl }

def originalArcTargetEquiv_overDisk (c i : K) (hi : i ^ 2 = -1) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    (Base K ⊗[B₀] W₀) ≃ₐ[Base K] Surface c := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  exact { originalArcTargetTensorEquiv c i hi with commutes' := originalArcTargetTensorEquiv_from_disk c i hi }

def actualOriginalArcTensorEndCenter (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (T : X.Modules) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
    Surface c →ₐ[Base K] (Base K ⊗[B₀] End T) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  exact nativeActualRelativeTensorCenter (originalArcTargetEquiv_overDisk c i hi) (originalWireEndScalar π T)

theorem actualOriginalArcTensorEndCenter_reads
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
          nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r))
    (d : Surface c) :
    F (actualOriginalArcTensorEndCenter c i hi π T d) =
      nativeActualGlobalEnd_scalarRingHom T' (nativeActualContractionGammaHom π' d) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
  let target := originalArcTargetEquiv_overDisk c i hi
  let old := originalWireEndScalar π T
  let actual := originalArcEndScalar_overDisk c π' T'
  have reads (w : W₀) :
      F ((1 : Base K) ⊗ₜ[B₀] old w) = actual (target ((1 : Base K) ⊗ₜ[B₀] w)) := by
    have targetRead : target ((1 : Base K) ⊗ₜ[B₀] w) = wireToAffineArc c i hi w :=
      originalArcTargetTensorEquiv_from_wire c i hi w
    rw [targetRead]
    exact (oldReads (nativeActualContractionGammaHom π w)).trans
      (congrArg (nativeActualGlobalEnd_scalarRingHom T')
        (nativeActualContractionGammaHom_natural π π' g (CommRingCat.ofHom (wireToAffineArc c i hi)) square w))
  exact nativeActualRelativeTensorCenter_reads target old F actual reads d

#print axioms actualOriginalArcTensorEndCenter
#print axioms actualOriginalArcTensorEndCenter_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
