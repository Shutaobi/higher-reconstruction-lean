import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31

/-! Exact transport of a contraction under a genuine linear
intertwiner. No homotopy class or chosen comparison is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
universe u v w
variable {R : Type u} [CommRing R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def foldTransportContraction31 (e : M ≃ₗ[R] N) (H : Module.End R M) : Module.End R N :=
  e.toLinearMap.comp (H.comp e.symm.toLinearMap)

theorem foldTransportContraction_eq31 (e : M ≃ₗ[R] N)
    (D : Module.End R M) (D' : Module.End R N)
    (hD : e.toLinearMap.comp D = D'.comp e.toLinearMap)
    (H : Module.End R M) (hH : D*H+H*D=1) :
    D' * foldTransportContraction31 e H + foldTransportContraction31 e H * D' = 1 := by
  have fwd (x : M) : e (D x) = D' (e x) := LinearMap.congr_fun hD x
  have inv (x : N) : e.symm (D' x) = D (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,fwd,e.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change D' (e (H (e.symm x))) + e (H (e.symm (D' x))) = x
  rw [← fwd, inv, ← map_add]
  exact (congrArg e (LinearMap.congr_fun hH (e.symm x))).trans (e.apply_symm_apply x)

#print axioms foldTransportContraction_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
