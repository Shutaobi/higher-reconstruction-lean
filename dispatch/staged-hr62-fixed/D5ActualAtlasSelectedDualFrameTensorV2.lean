import D5ActualAtlasSectionLocalizationTensorReadback
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The genuine original affine section module need not be free.
For a finite projective frame of the same T, use its actual restricted
vectors and target dual coefficients to write the inverse of the
literal base-change comparison. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct BigOperators
universe u v
variable {X : Scheme.{u}} {I : Type v} [Fintype I]
variable {T : X.Modules} {U W : X.Opens}

structure NativeActualSectionDualFrame (I : Type v) [Fintype I] (T : X.Modules) (U : X.Opens) where
  vector : I → chartSections U T
  coefficient : I → chartSections U T →ₗ[chartRing U] chartRing U
  total : ∀ x : chartSections U T, ∑ i, coefficient i x • vector i = x

structure NativeActualDualFrameFaceReads (h : W ≤ U) (F : NativeActualSectionDualFrame I T U) where
  targetCoeff : I → chartSections W T →ₗ[chartRing W] chartRing W
  target_total : ∀ y : chartSections W T, ∑ i, targetCoeff i y •
    nativeActualSectionsRestriction U W h T (F.vector i) = y
  coeff_reads : ∀ (i : I) (x : chartSections U T),
    targetCoeff i (nativeActualSectionsRestriction U W h T x) =
      (X.presheaf.map (homOfLE h).op).hom (F.coefficient i x)

theorem nativeActualDualFrame_tensor_readback
    (h : W ≤ U) (F : NativeActualSectionDualFrame I T U) (G : NativeActualDualFrameFaceReads h F) :
    letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∃ e : (chartRing W ⊗[chartRing U] chartSections U T) ≃ₗ[chartRing W] chartSections W T,
      ∀ x : chartSections U T, e ((1 : chartRing W) ⊗ₜ[chartRing U] x) =
        nativeActualSectionsRestriction U W h T x := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op W)
  let V : Type u := chartSections U T
  let Y : Type u := chartSections W T
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R Y := nativeActualSectionModule U W h T
  letI : IsScalarTower R D Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : V →ₗ[R] Y := nativeActualSectionsRestriction U W h T
  let forward : D ⊗[R] V →ₗ[D] Y :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton D (V →ₗ[R] Y) r)
  let back : Y →ₗ[D] D ⊗[R] V :=
    ∑ i, (G.targetCoeff i).smulRight ((1 : D) ⊗ₜ[R] F.vector i)
  have forward_tmul (a : D) (x : V) : forward (a ⊗ₜ[R] x) = a • r x := by
    change TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton D (V →ₗ[R] Y) r)
      (a ⊗ₜ[R] x) = a • r x
    rw [TensorProduct.AlgebraTensorModule.lift_tmul] <;> rfl
  have back_apply (y : Y) : back y = ∑ i, G.targetCoeff i y ⊗ₜ[R] F.vector i := by
    change (∑ i, (G.targetCoeff i).smulRight ((1 : D) ⊗ₜ[R] F.vector i)) y = _
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  have back_reads (x : V) : back (r x) = (1 : D) ⊗ₜ[R] x := by
    rw [back_apply]
    calc
      _ = ∑ i, algebraMap R D (F.coefficient i x) ⊗ₜ[R] F.vector i :=
        Finset.sum_congr rfl fun i _ => congrArg (fun a : D => a ⊗ₜ[R] F.vector i) (G.coeff_reads i x)
      _ = ∑ i, (1 : D) ⊗ₜ[R] (F.coefficient i x • F.vector i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          _ = ((F.coefficient i x) • (1 : D)) ⊗ₜ[R] F.vector i := by
            rw [Algebra.smul_def, mul_one]
          _ = _ := TensorProduct.smul_tmul _ _ _
      _ = (1 : D) ⊗ₜ[R] (∑ i, F.coefficient i x • F.vector i) := by
        rw [TensorProduct.tmul_sum]
      _ = _ := congrArg (fun y : V => (1 : D) ⊗ₜ[R] y) (F.total x)
  have right : forward.comp back = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change forward (back y) = y
    rw [back_apply, map_sum]
    simpa only [forward_tmul] using G.target_total y
  have left : back.comp forward = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change back (forward (a ⊗ₜ[R] x)) = a ⊗ₜ[R] x
    rw [forward_tmul, back.map_smul, back_reads, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact ⟨LinearEquiv.ofLinear forward back right left, fun x => (forward_tmul 1 x).trans (one_smul D _)⟩

theorem nativeActualDualFrameFace_localizes
    (h : W ≤ U) (F : NativeActualSectionDualFrame I T U) (G : NativeActualDualFrameFaceReads h F)
    (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
    IsLocalizedModule S
      (show chartSections U T →ₗ[chartRing U] chartSections W T from
        nativeActualSectionsRestriction U W h T) := by
  letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
  exact (nativeActualModuleLocalization_iff_tensorReadback U W h T S ringLoc).mpr
    (nativeActualDualFrame_tensor_readback h F G)

#print axioms nativeActualDualFrame_tensor_readback
#print axioms nativeActualDualFrameFace_localizes
end HigherReconstruction.D5ActualAffine
end
