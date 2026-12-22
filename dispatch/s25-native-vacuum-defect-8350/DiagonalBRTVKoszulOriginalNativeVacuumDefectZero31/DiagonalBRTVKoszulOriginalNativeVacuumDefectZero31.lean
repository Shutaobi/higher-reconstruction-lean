import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeVacuumSourceProjection31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeVacuumQuadraticProjection31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferDefectDelta31

/-! On a long word with the original vacuum, the two signed evaluations
agree, while the native differential term is zero. The unit and
normalization inputs are the invariants of the current partial transfer. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

theorem originalKoszulNative_defectVacuumZero31
    (m : Ops k (Sigma (J I))) (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (hm : BarNormalizedDefect.UnitOps g vac m) (hF : DGSide.Lift.Unital vac F)
    (w : List (Sigma (J I))) (hv : vac ∈ w) (long : 2 ≤ w.length) :
    originalPlusTransferDefect31 X g m F (word w) = 0 := by
  have hd : (X).d (F (word w)) = 0 := by
    rw [hF.higher w hv long,map_zero]
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hv
  have hs := originalKoszulNative_sourceVacuumProjection31 m F hm hF.nil hF.higher l r
  have ht := originalKoszulNative_quadraticVacuumProjection31 hF l r
  have same : DGSide.quadratic g F (word (l ++ vac :: r)) =
      F (insertionBar g m (word (l ++ vac :: r))) := ht.trans hs.symm
  simp only [originalPlusTransferDefect31,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.comp_apply,hd,zero_add,same,sub_self]

#print axioms originalKoszulNative_defectVacuumZero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
