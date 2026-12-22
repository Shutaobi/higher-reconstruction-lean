import HigherReconstruction.PaperJoins.Sec051PeifferKernelSquares

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open PeifferLinear PeifferBridge ResidueDual
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

/-- The original ternary in ker ∂. Its value is γ of the two native sections. -/
def originalGammaKernel (W : HAdjoin.Data k Λ) (s t : (balanced W).Choice)
    (a b c : W.words.fragment.H0) : LinearMap.ker (balanced W).bd :=
  ⟨gamma (balanced W).act t.σ (fun x y => t.v x y) a b c,
    ((balanced W).representative s t).property.1 a b c⟩

variable {D : Type u} [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]

/-- Evaluate the coefficient produced from equivariance squares at *any*
observation of its genuine odd coordinates. No kernel projection or proof of
membership has to be reduced after specialization to the geometric model. -/
theorem readGammaOfKernelSquares
    (W : HAdjoin.Data k Λ) (P : Parameter k W.words.fragment.H0 D)
    (s : (balanced W).Choice)
    (e : LinearMap.ker (balanced W).bd ≃ₗ[k] Omega k D)
    (hl : ∀ a (z : LinearMap.ker (balanced W).bd),
      e (kernelL W (s.σ a) z) = P.actions.left a (e z))
    (hr : ∀ a (z : LinearMap.ker (balanced W).bd),
      e (kernelR W (s.σ a) z) = P.actions.right (e z) a)
    (t : (balanced W).Choice) (a b c : W.words.fragment.H0)
    {V : Type u} (read : Omega k D → V)
    (out : LinearMap.ker (balanced W).bd → V)
    (each : ∀ z, read (e z) = out z) :
    read (((coefficientsOfKernelSquares W P s e hl hr).cycle t).val a b c) =
      out (originalGammaKernel W s t a b c) := by
  let p := coefficientsOfKernelSquares W P s e hl hr
  have hγ := PeifferBridge.Coefficients.cycle_formula
    (X:=balanced W) (s:=s) (a:=P.actions) p t a b c
  exact (congrArg read hγ).trans (each (originalGammaKernel W s t a b c))

#print axioms originalGammaKernel
#print axioms readGammaOfKernelSquares
end HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
end
