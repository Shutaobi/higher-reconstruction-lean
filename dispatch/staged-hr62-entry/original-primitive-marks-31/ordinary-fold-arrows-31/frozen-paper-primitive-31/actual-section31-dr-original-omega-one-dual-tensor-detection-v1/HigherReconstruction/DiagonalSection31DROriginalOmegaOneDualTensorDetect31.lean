import HigherReconstruction.DiagonalSection31DROriginalOmegaOneDualReadback31
import HigherReconstruction.HRFormsTower

/-! The two original Ω₁ coefficient polynomial tensors are detected inside
the actual form tensor after extension by an arbitrary coefficient space.
No finite basis or exactness of completion is assumed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open scoped TensorProduct
variable {k X Y V : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup V] [Module k V]

private theorem leftTensor_detect31 (f : X →ₗ[k] Y) (hin : Function.Injective f) :
    Function.Injective (f.lTensor V) := by
  have hk : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hin
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hk
  have hgf : (g.lTensor V).comp (f.lTensor V) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hg, LinearMap.lTensor_id]
  intro a b e
  have ha : (g.lTensor V) ((f.lTensor V) a) = a := DFunLike.congr_fun hgf a
  have hb : (g.lTensor V) ((f.lTensor V) b) = b := DFunLike.congr_fun hgf b
  exact ha.symm.trans ((congrArg (g.lTensor V) e).trans hb)

theorem dpoly_tensor_injective31 (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Function.Injective ((dpoly31 k).lTensor V) :=
  leftTensor_detect31 (dpoly31 k) (dpoly_injective31 k)

theorem poly_tensor_injective31 (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Function.Injective ((poly31 k).toLinearMap.lTensor V) :=
  leftTensor_detect31 (poly31 k).toLinearMap (poly_injective31 k)

#print axioms dpoly_tensor_injective31
#print axioms poly_tensor_injective31
end HigherReconstruction.HRForms.Line
end
