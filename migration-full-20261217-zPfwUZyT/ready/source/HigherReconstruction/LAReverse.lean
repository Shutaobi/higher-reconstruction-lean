import HigherReconstruction.LAFibre
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
open BarTriangular BarVariation BarCoderivation
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open DiagonalEnriched DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual
open PointRecovery.Morita HHPrimitive HHPrimitive.Anchor
open scoped Classical
universe v
set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} {m : Ops k (Sigma J)} {F : Rows k I (Sigma J)}
  (D : ChosenContraction b F)
  (t : Taylor b false (susp J) m F) (hm : ContactDescent.Small.Minimal (susp J) m)

local notation "Z" => Assemble.dg (HExt.model b false)

theorem outer_reverse (n : ℤ) (x : cycles (KoszulC b) n) (j : J n) :
    (D.outerMark t hm).symm (DFinsupp.single n
      (Assemble.grade (HExt.model b false) n (cls (KoszulC b) n x))) ⟨n,j⟩ =
      D.proj n x.val j := by
  let c : Π₀ r, COS.H Z r :=
    DFinsupp.single n (Assemble.grade (HExt.model b false) n (cls (KoszulC b) n x))
  have eq := congrArg (fun z : Π₀ r, COS.H Z r => z n)
    ((D.outerMark t hm).apply_symm_apply c)
  change D.outerMark t hm ((D.outerMark t hm).symm c) n = c n at eq
  rw [D.outer_at] at eq
  have r := (D.homogeneousMark t hm n).eq_symm_apply.mpr eq
  rw [show c n = Assemble.grade (HExt.model b false) n (cls (KoszulC b) n x) from
    DFinsupp.single_eq_same] at r
  rw [homogeneousMark,LinearEquiv.symm_trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply] at r
  exact congrArg (fun z : J n →₀ k => z j) r

#print axioms outer_reverse
end HigherReconstruction.ContactDescent.Small.SideData.ChosenContraction
end
