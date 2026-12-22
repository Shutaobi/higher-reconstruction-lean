import D5ActualOriginalEndToV76Pointed
import D5ActualOriginalPointedMove
import D5ActualTwoStageEndOverContraction

/-! Move the original V76 marked reduction onto the actual final
global End of the same iterated pullback. Both completed maps carry
the same original endomorphisms (in particular e₀ and every marked
summand) along the literal two tensors. -/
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
variable {K : Type u} [Field K] [CharZero K] {X Y Z : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K
attribute [local instance] centralAlg surfaceAlg timeAlg completeAlg
attribute [local instance high] Algebra.toModule

private def sectionOfPointed {R S U A Γ : Type u} [CommRing R] [CommRing S] [CommRing U]
    [Ring A] [Ring Γ] [Algebra R A] [Algebra U S] [Algebra U Γ]
    {f : Time.FibreMap R S} {ins : Γ →+* A}
    (_p : Pointed («R»:=R) (S:=S) (A:=A) (Γ:=Γ) U f ins) : Γ →+* A := ins

theorem actualOriginalCompletedEndPointed_exists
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
    (π'' : Z ⟶ Spec (CommRingCat.of (Local.BaseRing c))) (T'' : Z.Modules)
    (F₂ :
      letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
      letI : Algebra (Surface c) (End T') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') T'
      letI : Algebra (Local.BaseRing c) (End T'') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π'') T''
      (Local.BaseRing c ⊗[Surface c] End T') ≃ₐ[Local.BaseRing c] End T'') :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
    letI : Algebra (Surface c) (End T') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') T'
    letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
    letI : Algebra (Local.BaseRing c) (End T'') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π'') T''
    letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
    ∃ (a : End T →+* End T'') (p : Pointed («R»:=Local.BaseRing c) (S:=centralRing K)
        (Γ:=End T) (A:=End T'') (Ambient K) (timeMap c) a),
      (∀ x : End T, a x = F₂ ((1 : Local.BaseRing c) ⊗ₜ[Surface c] F ((1 : Base K) ⊗ₜ[B₀] x))) ∧
      (∀ x : End T, p.reduction.red (a x) = (1 : centralRing K) ⊗ₜ[Ambient K] x) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
  letI : Algebra (Surface c) (End T') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') T'
  letI : Algebra (Surface c) (Local.BaseRing c) := completedOriginalTargetAlgebra c
  letI : Algebra (Local.BaseRing c) (End T'') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π'') T''
  letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
  letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
    actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
  let F₁ := actualOriginalArcEndEquiv_overSurface c i hi π π' g square T T' F oldReads
  let E := nativeActualTwoStageEndOverContraction F₁ F₂
  let p := actualOriginalEndPointed c i hi π π' g square T T' F oldReads
  let q := p.moveToActualEnd E
  refine ⟨sectionOfPointed q, q, ?_, q.original⟩
  intro x
  change E ((1 : Local.BaseRing c) ⊗ₜ[Surface c] ((1 : Base K) ⊗ₜ[B₀] x)) = _
  have h : F₁ ((1 : Base K) ⊗ₜ[B₀] x) = F ((1 : Base K) ⊗ₜ[B₀] x) :=
    actualOriginalArcEndEquiv_overSurface_reads c i hi π π' g square T T' F oldReads _
  change nativeActualTwoStageEndOverContraction F₁ F₂
    ((1 : Local.BaseRing c) ⊗ₜ[Surface c] ((1 : Base K) ⊗ₜ[B₀] x)) = _
  rw [nativeActualTwoStageEndOverContraction_tmul, h]

#print axioms actualOriginalCompletedEndPointed_exists
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
