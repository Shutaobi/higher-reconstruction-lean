import HigherReconstruction.PaperJoins.Sec031ActualNativeStrictTruncatedFormsNaturality

/-! The actual strict truncation arrow has internal degree zero.  The
Koszul differential and bracket signs therefore commute with this very
arrow on homogeneous elementary form tensors.  The coefficient forms
come from the usual graded tensor construction; no additional forms or
DR hypotheses are introduced. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
variable (D₀ : DRData P j l M R)
variable {V W Z : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

/-- For homogeneous x of internal degree p and ω of form-degree a, the
two distinct bidegree summands of d(x⊗ω) remain the SAME signed summands
after the original R_m⊗id.  dω denotes the actual coefficient of form
differentiation, not a different choice of internal differential. -/
theorem strictNative_signed_d_summands31 (p : ℤ) (m : ℕ)
    (x : Trunc P j M p m) (ω : V) (dForm : V →ₗ[k] W) :
    (strictNativeTrunc31 D₀ (p+1) m).rTensor V ((d P j M p m x) ⊗ₜ[k] ω) =
      (d P l M p m (strictNativeTrunc31 D₀ p m x)) ⊗ₜ[k] ω ∧
    (strictNativeTrunc31 D₀ p m).rTensor W (((-1:k)^p) • (x ⊗ₜ[k] dForm ω)) =
      ((-1:k)^p) • ((strictNativeTrunc31 D₀ p m x) ⊗ₜ[k] dForm ω) := by
  constructor
  · simp only [LinearMap.rTensor_tmul,strictNative_d31]
  · simp only [map_smul,LinearMap.rTensor_tmul]

/-- For x of internal degree p, ω of form-degree a, y of internal
degree q and η of form-degree b, the actual graded tensor bracket has
sign (-1)^(a*q).  Since R preserves p and q, this precise sign is
unchanged on applying the actual R_m. -/
theorem strictNative_signed_bracket31 (p q a : ℤ) (m : ℕ)
    (x : Trunc P j M p m) (y : Trunc P j M q m)
    (ω : V) (η : W) (wedge : V →ₗ[k] W →ₗ[k] Z) :
    (strictNativeTrunc31 D₀ (p+q) m).rTensor Z
      (((-1:k)^(a*q)) • ((b P j M p q m x y) ⊗ₜ[k] wedge ω η)) =
      ((-1:k)^(a*q)) •
        ((b P l M p q m (strictNativeTrunc31 D₀ p m x)
          (strictNativeTrunc31 D₀ q m y)) ⊗ₜ[k] wedge ω η) := by
  simp only [map_smul,LinearMap.rTensor_tmul,strictNative_bracket31]

#print axioms strictNative_signed_d_summands31
#print axioms strictNative_signed_bracket31
end HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
end
