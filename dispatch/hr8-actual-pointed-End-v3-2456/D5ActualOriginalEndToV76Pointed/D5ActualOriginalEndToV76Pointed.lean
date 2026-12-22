import D5ActualOriginalArcEndOnManuscriptCoordinates
import D5ActualOriginalArcEndSurfaceTower
import HigherReconstruction.D5GeoCompletedChartCorners

/-! Install V76's actualPointed on the same old marked T with the
literal two tensor operations. Its Surface(c) action is the actual
contraction, and its Ambient action is the original wire's action
read in the manuscript coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift Cech
open Moment.Transfer.GeometryMap.Reduction
open HROriginalKMOriginalWireArcEquation
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget HROriginalKMArcEndScalar
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

def actualOriginalEndPointed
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
    letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
    letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
      actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    Pointed («R»:=Local.BaseRing c) (S:=centralRing K) (Γ:=End T)
      (A:=Local.BaseRing c ⊗[Surface c] (Base K ⊗[B₀] End T))
      (Ambient K) (timeMap c) (ChartLift.originalSection c (Γ:=End T)) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
  letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
    actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : IsScalarTower B₀ (Ambient K) (End T) := originalWireEndManuscriptAmbientTower i π T
  letI : IsScalarTower (Base K) (Surface c) (Base K ⊗[B₀] End T) :=
    actualOriginalArcTensorEndSurface_tower c i hi π π' g square T T' F oldReads
  exact ChartLift.actualPointed c rfl (actualOriginalArcEnd_onManuscriptCoordinates c i hi π π' g square T T' F oldReads)

#print axioms actualOriginalEndPointed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
