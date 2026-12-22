import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31
import HigherReconstruction.HHBarBareTarget

/-! The actual cutoff Taylor word map lands in the original native
integer fibres. Every live branch is the already chosen same-A
cochain inserted by Assemble.put; the other branches are the zero
extension of this cutoff, not a claim that all higher rows vanish. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

theorem originalShortBasisNativeCell_weight31 (w : List (Sigma (J I))) :
    originalShortBasisNativeCellThroughFour31 A w ∈ (X).W (degree wgt w+1) := by
  match w with
  | [] =>
    change (0 : (X).T) ∈ _
    exact Submodule.zero_mem _
  | [a] =>
    have e : degree wgt [a]+1 = a.1 := by
      simp only [degree,susp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    rw [e]
    exact ⟨A.s a.1 (Pi.single a.2 1),rfl⟩
  | [a,d] =>
    have e : degree wgt [a,d]+1 = a.1+d.1-1 := by
      simp only [degree,susp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    rw [e]
    exact ⟨originalShortF2BasisCochain31 A a d,rfl⟩
  | [a,d,e] =>
    have h : degree wgt [a,d,e]+1 = a.1+d.1+e.1-2 := by
      simp only [degree,susp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    rw [h]
    exact ⟨originalShortF3BasisCochain31 A a d e,rfl⟩
  | [a,d,e,f] =>
    have h : degree wgt [a,d,e,f]+1 = originalShortQuarticBasisDegree31 a d e f := by
      change degree wgt [a,d,e,f]+1 = a.1+d.1+e.1+f.1-3
      simp only [degree,susp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    rw [h]
    exact ⟨originalShortF4BasisCochain31 A a d e f,rfl⟩
  | _::_::_::_::_::_ =>
    change (0 : (X).T) ∈ _
    exact Submodule.zero_mem _

theorem originalShortBasisWordMap_weight31 :
    HigherReconstruction.HHPrimitive.COS.Back.Weight X wgt 1
      (originalShortBasisWordMapThroughFour31 A) := by
  intro w
  rw [originalShortBasisWordMap_read31]
  exact originalShortBasisNativeCell_weight31 A w

#print axioms originalShortBasisNativeCell_weight31
#print axioms originalShortBasisWordMap_weight31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
