import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralFieldTensorCohomPureSpan21
import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeScalarDifferential21
import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientMap21

/-! For the exact field-tensor cohomology of the recorded Z, its actual
pure-cycle classes are closed under every K-scalar. Additive maps to the
same refolded native cohomology are therefore determined by these classes,
without requiring a K-linear structure on the comparison built from β. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open SYStalk.OmegaCup31
open DiagonalClasses (cycles cls)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

theorem actualTransportedRightLiteralFieldTensorPure_smul21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (n : ℤ) (a c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) (n+1)) :
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k (P k I)
    let E := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K E
    a • cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1)
        (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z)) =
      cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1)
        ((a*c) ⊗ₜ[k] DiagonalDGA.reduceCycle φ z)) := by
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k (P k I)
  let E := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K E
  let z₀ : cycles E (n+1) := DiagonalDGA.reduceCycle φ z
  let u : K ⊗[k] cycles E (n+1) := c ⊗ₜ[k] z₀
  let L : (K ⊗[k] cycles E (n+1)) →ₗ[K] DiagonalClasses.H C (n+1) :=
    (cls C (n+1)).comp (nativeCoefficientTensorCycles21 K E (n+1))
  have hu : a • u = (a*c) ⊗ₜ[k] z₀ := TensorProduct.smul_tmul' a c z₀
  change a • L u = L ((a*c) ⊗ₜ[k] z₀)
  exact (L.map_smul a u).symm.trans (congrArg (fun x => L x) hu)

theorem actualTransportedRightLiteralFieldTensorCohomAdditiveExt21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (n : ℤ) :
    letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k (P k I)
    let E := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K E
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap (P k I) (P K I)) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let T := DiagonalClasses.H (DiagonalTensor.forget (algebraMap K (P K I)) D₁) (n+1)
    let gen (c : K) (z : cycles D (n+1)) :=
      cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1)
        (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
    ∀ f G : DiagonalClasses.H C (n+1) →+ T,
      (∀ (c : K) (z : cycles D (n+1)), f (gen c z) = G (gen c z)) → f = G := by
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k (P k I)
  let E := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K E
  let U := DiagonalClasses.H C (n+1)
  let gen (c : K) (z : cycles D (n+1)) : U :=
    cls C (n+1) (nativeCoefficientTensorCycles21 K E (n+1)
      (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))
  let S : Set U := {x | ∃ (c : K) (z : cycles D (n+1)), gen c z = x}
  refine fun f G h => ?_
  let V : Submodule K U :=
    { carrier := {x | ∀ t : K, f (t • x) = G (t • x)}
      zero_mem' := by
        intro t
        change f (t • (0 : U)) = G (t • (0 : U))
        rw [smul_zero,f.map_zero,G.map_zero]
      add_mem' := by
        intro x y hx hy t
        have hx₀ : ∀ t : K, f (t • x) = G (t • x) := hx
        have hy₀ : ∀ t : K, f (t • y) = G (t • y) := hy
        change f (t • (x+y)) = G (t • (x+y))
        rw [smul_add,f.map_add,G.map_add,hx₀ t,hy₀ t]
      smul_mem' := by
        intro a x hx t
        have hx₀ : ∀ t : K, f (t • x) = G (t • x) := hx
        change f (t • (a • x)) = G (t • (a • x))
        exact (congrArg (fun y => f y) (mul_smul t a x).symm).trans
          ((hx₀ (t*a)).trans (congrArg (fun y => G y) (mul_smul t a x))) }
  have hSV : Submodule.span K S ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,z,rfl⟩
    change ∀ a : K, f (a • gen c z) = G (a • gen c z)
    intro a
    have hmul : a • gen c z = gen (a*c) z :=
      actualTransportedRightLiteralFieldTensorPure_smul21 hb Z n a c z
    exact (congrArg (fun y => f y) hmul).trans
      ((h (a*c) z).trans (congrArg (fun y => G y) hmul.symm))
  have hspan : Submodule.span K S = ⊤ :=
    actualTransportedRightLiteralFieldTensorCohomPureSpan21 (K:=K) hb Z n
  rw [hspan] at hSV
  apply AddMonoidHom.ext
  intro x
  have hx : x ∈ V := hSV Submodule.mem_top
  have hx₀ : ∀ a : K, f (a • x) = G (a • x) := hx
  simpa only [one_smul] using hx₀ 1

#print axioms actualTransportedRightLiteralFieldTensorPure_smul21
#print axioms actualTransportedRightLiteralFieldTensorCohomAdditiveExt21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
