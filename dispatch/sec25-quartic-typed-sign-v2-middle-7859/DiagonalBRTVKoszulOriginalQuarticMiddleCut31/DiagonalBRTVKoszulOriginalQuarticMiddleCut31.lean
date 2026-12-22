import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The 2+2 target cut on the original shortened Koszul words. Its
two entries are the actual binary Taylor rows of the same SDR. The
prefix sign is the sum of the two suspended degrees, not the degree
of the unsuspended left row. Read this cut and its differential only;
no quartic closure or all-word transfer is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

def koszulQuarticMiddleCut31 {p q r s u v t : ℤ}
    (el : p+q=u+1) (er : r+s=v+1) (et : u+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).X t :=
  koszulSign k ((p-1)+(q-1)) •
    (HExt.model b false).m et (koszulTransferF231 A el x y) (koszulTransferF231 A er z w)

theorem koszulQuarticMiddleCut_flat31 {p q r s u v t : ℤ}
    (el : p+q=u+1) (er : r+s=v+1) (et : u+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    into b false t (koszulQuarticMiddleCut31 A el er et x y z w) =
      koszulSign k ((p-1)+(q-1)) •
        Square.product (into b false u (koszulTransferF231 A el x y))
          (into b false v (koszulTransferF231 A er z w)) := by
  rw [koszulQuarticMiddleCut31,map_smul,into_mul]

theorem koszulQuarticMiddleCut_diff31 {p q r s u v t : ℤ}
    (el : p+q=u+1) (er : r+s=v+1) (et : u+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).d t (koszulQuarticMiddleCut31 A el er et x y z w) =
      koszulSign k ((p-1)+(q-1)) •
        (HExt.model b false).m (show (u+1)+v=t+1 by omega)
          (A.s (u+1) (koszulTransferM231 A el x y) - koszulSignedLiftProduct31 A el x y)
          (koszulTransferF231 A er z w) -
        (HExt.model b false).m (show u+(v+1)=t+1 by omega)
          (koszulTransferF231 A el x y)
          (A.s (v+1) (koszulTransferM231 A er z w) - koszulSignedLiftProduct31 A er z w) := by
  have e₀ : (p-1)+(q-1)=u-1 := by omega
  have hsign : koszulSign k ((p-1)+(q-1)) * koszulSign k u = -1 := by
    rw [e₀]
    exact koszulCubicFrontScalar31 (k:=k) u
  have hleft := eq_sub_of_add_eq (koszulTransfer_arityTwo31 A el x y)
  have hright := eq_sub_of_add_eq (koszulTransfer_arityTwo31 A er z w)
  simp only [koszulQuarticMiddleCut31,map_smul,(HExt.model b false).leibniz et,
    Characteristic.DiagonalBar.twist_as_sign (k:=k) u,smul_add,smul_smul,hleft,hright]
  rw [hsign]
  let P₀ : (SideData.KoszulC b).X (t+1) :=
    koszulSign k ((p-1)+(q-1)) •
      (HExt.model b false).m (show (u+1)+v=t+1 by omega)
        (A.s (u+1) (koszulTransferM231 A el x y) - koszulSignedLiftProduct31 A el x y)
        (koszulTransferF231 A er z w)
  let Q₀ : (SideData.KoszulC b).X (t+1) :=
    (HExt.model b false).m (show u+(v+1)=t+1 by omega)
      (koszulTransferF231 A el x y)
      (A.s (v+1) (koszulTransferM231 A er z w) - koszulSignedLiftProduct31 A er z w)
  change P₀ + (-1 : k) • Q₀ = P₀ - Q₀
  have h : (-1 : k) • Q₀ = -Q₀ := by
    simpa only [one_smul] using (neg_smul (1 : k) Q₀)
  exact (congrArg (fun z : (SideData.KoszulC b).X (t+1) => P₀ + z) h).trans
    (sub_eq_add_neg P₀ Q₀).symm

#print axioms koszulQuarticMiddleCut31
#print axioms koszulQuarticMiddleCut_flat31
#print axioms koszulQuarticMiddleCut_diff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
