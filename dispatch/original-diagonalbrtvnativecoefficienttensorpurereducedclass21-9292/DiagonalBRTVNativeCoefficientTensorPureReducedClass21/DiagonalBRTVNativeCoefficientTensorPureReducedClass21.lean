import HigherReconstruction.DiagonalBRTVNativeCochainCoefficientTensor21
import HigherReconstruction.DiagonalDGAClasses

/-! Eliminate the two pure tensor cycle projections before passing to
their cohomology classes. This is the raw representative calculation
for the same cochains and maps; it uses no flatness or quasi premise. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles cls onCycles onH onH_cls)
open scoped TensorProduct
universe u
variable {k K A B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing A] [CommRing B] [Algebra A B]

theorem nativeCoefficientTensorPureReducedClass21
    (φ : k →+* A) (ψ : K →+* B) (D : Cochain.{u,u} A) (E : Cochain.{u,u} B)
    (j : ℤ) (J : Chain (nativeCoefficientTensor21 B D) E)
    (Φ : Chain (nativeCoefficientTensor21 K (DiagonalTensor.forget φ D))
      (DiagonalTensor.forget ψ E))
    (c : K) (b : B) (z : cycles D j)
    (h : Φ.app j (c ⊗ₜ[k] (DiagonalDGA.reduceCycle φ z).val) = J.app j (b ⊗ₜ[A] z.val)) :
    let D₀ := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K D₀
    onH Φ j (cls C j (nativeCoefficientTensorCycles21 K D₀ j (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z))) =
      DiagonalDGA.reduceH ψ E j
        (cls E j (onCycles J j (nativeCoefficientTensorCycles21 B D j (b ⊗ₜ[A] z)))) := by
  let D₀ := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K D₀
  let C₁ := nativeCoefficientTensor21 B D
  let T := DiagonalTensor.forget ψ E
  let z₀ : cycles D₀ j := DiagonalDGA.reduceCycle φ z
  let x : cycles C j := nativeCoefficientTensorCycles21 K D₀ j (c ⊗ₜ[k] z₀)
  let y : cycles C₁ j := nativeCoefficientTensorCycles21 B D j (b ⊗ₜ[A] z)
  have hx : x.val = c ⊗ₜ[k] z₀.val :=
    nativeCoefficientTensorCycles_tmul_val21 K D₀ j c z₀
  have hy : y.val = b ⊗ₜ[A] z.val :=
    nativeCoefficientTensorCycles_tmul_val21 B D j b z
  have hx' : Φ.app j x.val = Φ.app j (c ⊗ₜ[k] z₀.val) :=
    congrArg (fun v : C.X j => Φ.app j v) hx
  have hy' : J.app j y.val = J.app j (b ⊗ₜ[A] z.val) :=
    congrArg (fun v : C₁.X j => J.app j v) hy
  have hCycle : onCycles Φ j x = DiagonalDGA.reduceCycle ψ (onCycles J j y) :=
    Subtype.ext (hx'.trans (h.trans hy'.symm))
  change onH Φ j (cls C j x) = DiagonalDGA.reduceH ψ E j (cls E j (onCycles J j y))
  exact (onH_cls Φ x).trans
    ((congrArg (cls T j) hCycle).trans (DiagonalDGA.reduceH_cls ψ (onCycles J j y)).symm)

#print axioms nativeCoefficientTensorPureReducedClass21
end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
