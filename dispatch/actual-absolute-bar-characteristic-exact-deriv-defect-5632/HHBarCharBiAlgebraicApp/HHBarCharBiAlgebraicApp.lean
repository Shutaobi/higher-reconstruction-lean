import HigherReconstruction.HHBarCharBiCochainEvalDefect
import HigherReconstruction.HHBarCharMatrixCoeval

/-! Lift the arbitrary-cochain formula through the *original* homogeneous
matrix frame. The target is the same ordinaryK b and the two actions are
those used for the closed coeval in the characteristic-map proof. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (θ theta_grade bd twist_as_sign algebraicCoeval
  algebraicCoeval_grade algebraicCoeval_defect algebraicSymbol eval_compatible markedTest)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {p q t : ℤ}

def algebraicApp {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) (e : (p+1)+q=t) :
    (DiagonalBar.bar (source ad)).X q →ₗ[k] (ordinaryK b).X t where
  toFun v := ⟨decode k T (algebraicCoeval (source ad) p z v.val),(decode_degree _ (by
    intro i hi
    have h := algebraicCoeval_grade (source ad) hz v.property i hi
    unfold g at h
    omega)).1⟩
  map_add' v w := Subtype.ext (by
    change decode k T (algebraicCoeval (source ad) p z (v.val+w.val)) =
      decode k T (algebraicCoeval (source ad) p z v.val) +
      decode k T (algebraicCoeval (source ad) p z w.val)
    rw [map_add,map_add])
  map_smul' r v := Subtype.ext (by
    change decode k T (algebraicCoeval (source ad) p z (r • v.val)) =
      r • decode k T (algebraicCoeval (source ad) p z v.val)
    rw [map_smul,map_smul])

theorem algebraicApp_cycle (z : (source ad).bar.cycles p) (e : (p+1)+q=t)
    (v : (DiagonalBar.bar (source ad)).X q) :
    algebraicApp ad (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val from z.property.1) e v =
      (toTarget ad (markedTest z)).app e v := by
  apply Subtype.ext
  rfl

theorem algebraicApp_left {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) {r s l : ℤ}
    (e : r+q=s) (d : (p+1)+q=t) (h : (p+1)+s=l)
    (x : (algebra ad).c.X r) (v : (DiagonalBar.bar (source ad)).X q) :
    algebraicApp ad hz h ((frame ad).bi.left e x v) =
      twist ((p+1)*r) (ordinaryMul b (show r+t=l by omega)
        ((incl ad).f.app r x) (algebraicApp ad hz d v)) := by
  rw [twist_as_sign (k:=k)]
  apply Subtype.ext
  change decode k T (algebraicCoeval (source ad) p z
        (DiagonalBar.left (source ad) ((frame ad).encode r x) v.val)) =
    koszulSign k ((p+1)*r) • (x.val * decode k T (algebraicCoeval (source ad) p z v.val))
  have c := eval_compatible (source ad) (p+1) (algebraicSymbol z)
  rw [(c _ v.val v.property.1).1,theta_grade _ ((frame ad).grade x),sub_add_cancel]
  change decode k T (product k T _ _) = _
  rw [decode_mul,map_smul,frame_decode,coeff_smul,smul_mul_assoc,coeff_smul]

theorem algebraicApp_right {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) {r s l : ℤ}
    (e : r+q=s) (d : (p+1)+r=t) (h : (p+1)+s=l)
    (v : (DiagonalBar.bar (source ad)).X r) (x : (algebra ad).c.X q) :
    algebraicApp ad hz h ((frame ad).bi.right e v x) =
      ordinaryMul b (show t+q=l by omega) (algebraicApp ad hz d v) ((incl ad).f.app q x) := by
  apply Subtype.ext
  change decode k T (algebraicCoeval (source ad) p z
      (DiagonalBar.right (source ad) (θ g 1 ((frame ad).encode q x)) v.val)) =
      decode k T (algebraicCoeval (source ad) p z v.val) * x.val
  have c := eval_compatible (source ad) (p+1) (algebraicSymbol z)
  rw [(c _ v.val v.property.1).2]
  change decode k T (product k T _ _) = _
  rw [decode_mul,frame_decode]

theorem algebraicApp_d {z : Op k (Index k T)} (hz : HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z) (e : (p+1)+q=t)
    (v : (DiagonalBar.bar (source ad)).X q) :
    (ordinaryK b).d t (algebraicApp ad hz e v) =
      twist (p+1) (algebraicApp ad hz (show (p+1)+(q+1)=t+1 by omega)
        ((DiagonalBar.bar (source ad)).d q v)) -
      algebraicApp ad ((source ad).bar.diff_form hz) (show (p+1)+1+q=t+1 by omega) v := by
  rw [twist_as_sign (k:=k)]
  apply Subtype.ext
  change delta (D b) (decode k T (algebraicCoeval (source ad) p z v.val)) =
    koszulSign k (p+1) • decode k T
        (algebraicCoeval (source ad) p z (bd (source ad) v.val)) -
      decode k T (algebraicCoeval (source ad) (p+1) ((source ad).bar.diff p z) v.val)
  rw [← decode_d ad]
  change decode k T ((source ad).d (algebraicCoeval (source ad) p z v.val)) =
    koszulSign k (p+1) • decode k T
        (algebraicCoeval (source ad) p z (bd (source ad) v.val)) -
      decode k T (algebraicCoeval (source ad) (p+1) ((source ad).bar.diff p z) v.val)
  rw [algebraicCoeval_defect (source ad) hz v.property.1,map_sub,map_smul]

#print axioms algebraicApp_cycle
#print axioms algebraicApp_left
#print axioms algebraicApp_right
#print axioms algebraicApp_d
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
