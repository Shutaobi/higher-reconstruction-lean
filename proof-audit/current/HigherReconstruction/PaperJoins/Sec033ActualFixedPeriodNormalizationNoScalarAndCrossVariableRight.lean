import HigherReconstruction.PaperJoins.Sec033ActualRelativeScalarIntervalGivesFormalRightEquivalence
import HigherReconstruction.OddRoofDiscPotential

/-! The original scalar renormalization disappears for the ACTUAL
associated graded map preserving the chosen degree-two period.
The linear coordinate isomorphism remains; right equivalence is
transported across it without an arbitrary unit. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.OddRoof.DiscChart
open LinearRoof
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
set_option maxHeartbeats 850000

theorem actualFixedEvenPeriodScalarOne33 (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (h : L.e (Unary.U k I)=Unary.U k J) : evenScalar L=1 := by
  apply Units.ext
  have e := (even_formula L).2.2.1
  have hz : ((evenScalar L).val-1) • Unary.U k J=0 := by
    rw [sub_smul,one_smul,←e,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right u_nonzero)

theorem actualFixedEvenNormalizedRight33 (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (h : L.e (Unary.U k I)=Unary.U k J) (f : MvPowerSeries J k) :
    normalized L f=changeVars (evenGL L) f := by
  rw [normalized,actualFixedEvenPeriodScalarOne33 L h,inv_one]
  exact one_smul _ _

theorem actualFixedOddPeriodDownstairs33 (L : Unary.Strict (oddWeights k I) (oddWeights k J))
    (h : L.e (base (Unary.U k I))=base (Unary.U k J)) :
    (downstairs L).e (Unary.U k I)=Unary.U k J := by
  apply base_inj
  exact (projected_base L _).trans h

theorem actualFixedOddNormalizedRight33 (L : Unary.Strict (oddWeights k I) (oddWeights k J))
    (h : L.e (base (Unary.U k I))=base (Unary.U k J)) (f : MvPowerSeries J k) :
    normalized (downstairs L) f = changeVars (oddGL L) f := by
  rw [actualFixedEvenNormalizedRight33 (downstairs L) (actualFixedOddPeriodDownstairs33 L h),same_GL]

/-- The same residuals from the original normalized chart and the fixed
actual strict even map become genuinely right equivalent, across
different variable index types. -/
theorem actualFixedPeriodRelativeSourceRight33 (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (hU : L.e (Unary.U k I)=Unary.U k J) (o : Weight.Labels I) {W : ℕ} (hw : 1<W)
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (e : Weight.RelativeConnected33 o W (Weight.source f) (Weight.source (normalized L h))) :
    ∃ F : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,F h=f := by
  obtain ⟨g,hg⟩ := Weight.actualRelativeSourceRight33 hw e
  rw [actualFixedEvenNormalizedRight33 L hU] at hg
  exact ⟨(changeVars (evenGL L)).trans g,hg⟩

#print axioms actualFixedEvenPeriodScalarOne33
#print axioms actualFixedEvenNormalizedRight33
#print axioms actualFixedOddNormalizedRight33
#print axioms actualFixedPeriodRelativeSourceRight33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
