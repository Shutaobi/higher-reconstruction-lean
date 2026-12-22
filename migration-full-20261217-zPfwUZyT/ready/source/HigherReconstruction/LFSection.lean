import HigherReconstruction.LFRow
import HigherReconstruction.LFSigns

/-! The homogeneous source section is the one already chosen in the
split contraction, using its original projections on cycles. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SplitRecord
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide Native
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 32000
set_option maxRecDepth 2300
variable {k I : Type} [Field k] [Fintype I] {J : ℤ → Type} [∀ n, Fintype (J n)]
  {b : I → P k I} (A : SplitRecord b J)
local notation "Kdg" => (Assemble.dg (HExt.model b false))
local notation "Z" => (HExt.model b false)
def origin (live : Nontrivial (COS.H Kdg 0)) : Live k := ⟨Kdg,live⟩

def chosen (n : ℤ) : COS.H Kdg n →ₗ[k] At.cycles (Kdg).W (Kdg).d n :=
  (Assemble.onCycle Z n).comp ((A.D.sec n).comp
    ((A.D.onH n).comp (Assemble.grade Z n).symm.toLinearMap))

theorem chosen_mark (n : ℤ) (x : COS.H Kdg n) :
    (At.boundaries (Kdg).W (Kdg).d n).mkQ (A.chosen n x) = x := by
  change Assemble.grade Z n
    (cls (SideData.KoszulC b) n (A.D.sec n (A.D.onH n ((Assemble.grade Z n).symm x)))) = x
  rw [A.D.right,LinearEquiv.apply_symm_apply]

theorem chosen_value (n : ℤ) (j : J n) :
    A.chosen n (A.value n j) = Assemble.onCycle Z n (A.D.sec n (Pi.single j 1)) := by
  change Assemble.onCycle Z n
    (A.D.sec n (A.D.onH n ((Assemble.grade Z n).symm (A.value n j)))) = _
  rw [value,LinearEquiv.symm_apply_apply,A.D.left]

theorem chosen_letter (n : ℤ) (j : J n) :
    real A.t (word [⟨n,j⟩]) = (A.chosen n (A.value n j)).val := by
  have hs := real_grade A.t [⟨n,j⟩]
  rw [show degree (susp J) [⟨n,j⟩] + 1 = n by simp [degree,susp]] at hs
  apply detect hs (A.chosen n (A.value n j)).property.1
  rw [flat_row,A.chosen_value]
  exact (A.D.forward n j).symm.trans (read_put n _).symm

theorem signed_single {L : Live k} (Q : Frame L)
    (s : ∀ n : ℤ, COS.H L.val n →ₗ[k] Cy L n)
    (i : Q.I) (n : ℤ) (x : COS.H L.val n)
    (hx : Q.mark (Finsupp.single i 1) = DFinsupp.single n x) :
    lift s Q.conjugate (Finsupp.single i 1) =
      DFinsupp.single n (koszulSign k n • s n x) := by
  change DFinsupp.mapRange.linearMap s (Frame.signH L
    (Q.mark (Finsupp.single i 1))) = _
  rw [hx,Frame.signH_single]
  apply DFinsupp.ext
  intro j
  change s j ((DFinsupp.single n (koszulSign k n • x) : Π₀ a, COS.H L.val a) j) = _
  by_cases h : j = n
  · subst j
    rw [DFinsupp.single_eq_same,DFinsupp.single_eq_same,map_smul]
  · rw [DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,map_zero]

#print axioms origin
#print axioms chosen
#print axioms chosen_mark
#print axioms chosen_value
#print axioms chosen_letter
#print axioms signed_single
end HigherReconstruction.ContactDescent.Small.SplitRecord
end
