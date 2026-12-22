import HigherReconstruction.PaperJoins.Sec051NativeCOSWordActions
import HigherReconstruction.PeifferBridge
import HigherReconstruction.PeifferOmegaTransport

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open PeifferLinear PeifferBridge ResidueDual
universe u
variable {k Λ D : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (W : HAdjoin.Data k Λ) (P : Parameter k W.words.fragment.H0 D)
    (s : (balanced W).Choice)
    (e : LinearMap.ker (balanced W).bd ≃ₗ[k] Omega k D)
    (hl : ∀ a (z : LinearMap.ker (balanced W).bd),
      e (kernelL W (s.σ a) z) = P.actions.left a (e z))
    (hr : ∀ a (z : LinearMap.ker (balanced W).bd),
      e (kernelR W (s.σ a) z) = P.actions.right (e z) a)

/-- Reuse the two equivariance laws on the original quotient kernel, with
no action or tensor-product instance reconstructed at a geometric frame. -/
def coefficientsOfKernelSquares :
    PeifferBridge.Coefficients (balanced W) s P.actions :=
  ⟨e, fun a b hb => hl a ⟨b,hb⟩, fun a b hb => hr a ⟨b,hb⟩⟩

theorem coefficientsOfKernelSquares_e :
    (coefficientsOfKernelSquares W P s e hl hr).e = e := rfl

#check @coefficientsOfKernelSquares
#print axioms coefficientsOfKernelSquares
#print axioms coefficientsOfKernelSquares_e
end HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
end
