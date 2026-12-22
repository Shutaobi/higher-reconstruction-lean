import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureReducedClass21

/-! Consume the native constant-tensor read as the chain package which
actually exposes it. The result type is inferred from the checked 9292
theorem, not re-elaborated as a second expanded quotient equality.
PLift holds just that proof; its down projection changes no carrier. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles)
open scoped TensorProduct
universe u
variable {k K A B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing A] [CommRing B] [Algebra A B]

def nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21
    (φ : k →+* A) (ψ : K →+* B) (D : Cochain.{u,u} A) (E : Cochain.{u,u} B)
    (J : Chain (nativeCoefficientTensor21 B D) E) (constant : K → B)
    (p : {Φ : Chain (nativeCoefficientTensor21 K (DiagonalTensor.forget φ D))
        (DiagonalTensor.forget ψ E) //
      ∀ (i : ℤ) (a : K) (x : (DiagonalTensor.forget φ D).X i),
        Φ.app i (a ⊗ₜ[k] x) = J.app i ((constant a) ⊗ₜ[A] (show D.X i from x))})
    (j : ℤ) (c : K) (z : cycles D j) :=
  PLift.up
    (nativeCoefficientTensorPureReducedClass21 φ ψ D E j J p.val c (constant c) z
      (p.property j c (DiagonalDGA.reduceCycle φ z).val))

#print axioms nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21
end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
