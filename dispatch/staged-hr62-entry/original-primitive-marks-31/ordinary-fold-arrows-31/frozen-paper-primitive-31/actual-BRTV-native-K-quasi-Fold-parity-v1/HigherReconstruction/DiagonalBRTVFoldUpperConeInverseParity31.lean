import HigherReconstruction.DiagonalBRTVFoldUpperConeInverse31
import HigherReconstruction.DiagonalBRTVFoldContractionTransport31

/-! Keep the original degrees of the inverse and its two homotopies
when transporting an odd cone contraction and projecting its blocks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
universe u v w
variable {R : Type u} [CommRing R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem foldTransportContraction_swaps31 (e : M ≃ₗ[R] N) (H P Q : Module.End R M)
    (P' Q' : Module.End R N)
    (hP : e.toLinearMap.comp P = P'.comp e.toLinearMap)
    (hQ : e.toLinearMap.comp Q = Q'.comp e.toLinearMap) (h : Q*H=H*P) :
    Q' * foldTransportContraction31 e H = foldTransportContraction31 e H * P' := by
  have p (x : M) : e (P x) = P' (e x) := LinearMap.congr_fun hP x
  have q (x : M) : e (Q x) = Q' (e x) := LinearMap.congr_fun hQ x
  have inv (x : N) : P (e.symm x) = e.symm (P' x) := by
    apply e.injective
    rw [p,e.apply_symm_apply,e.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change Q' (e (H (e.symm x))) = e (H (e.symm (P' x)))
  rw [← q, ← inv]
  exact congrArg e (LinearMap.congr_fun h (e.symm x))

theorem foldUpperInverse_projected31 (H : Module.End R (N × M))
    (P_N Q_N : Module.End R N) (P_M Q_M : Module.End R M)
    (h : (Q_N.prodMap Q_M) * H = H * (P_N.prodMap P_M)) :
    Q_M.comp (foldUpperClosedInverse31 H) = (foldUpperClosedInverse31 H).comp P_N ∧
    Q_N.comp (foldUpperHomotopyB31 H) = (foldUpperHomotopyB31 H).comp P_N ∧
    Q_M.comp (foldUpperHomotopyA31 H) = (foldUpperHomotopyA31 H).comp P_M := by
  have hN (x : N) :
      (Q_N (H (x,0)).1,Q_M (H (x,0)).2) = H (P_N x,0) := by
    have he := LinearMap.congr_fun h (x,0)
    change (Q_N (H (x,0)).1,Q_M (H (x,0)).2) = H (P_N x,P_M 0) at he
    rw [map_zero] at he
    exact he
  refine ⟨LinearMap.ext fun x => congrArg Prod.snd (hN x),
    LinearMap.ext fun x => congrArg Prod.fst (hN x),?_⟩
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun h (0,x)
  change (Q_N (H (0,x)).1,Q_M (H (0,x)).2) = H (P_N 0,P_M x) at he
  rw [map_zero] at he
  change Q_M (-(H (0,x)).2) = -((H (0,P_M x)).2)
  rw [map_neg]
  exact congrArg Neg.neg (congrArg Prod.snd he)

#print axioms foldTransportContraction_swaps31
#print axioms foldUpperInverse_projected31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
