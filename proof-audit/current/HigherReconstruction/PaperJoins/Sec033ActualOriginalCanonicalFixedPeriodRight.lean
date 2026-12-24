import HigherReconstruction.PaperJoins.Sec033ActualOriginalFixedPeriodKoszulZigzagRight
import HigherReconstruction.PaperJoins.Sec033ActualCanonicalNativeKoszulPeriodDG

/-! Final compatible-model form of Remark 3.3. The two fixed period
DG structures are constructed internally on the actual primitive
Koszul models by literal native multiplication by u. The only
comparison hypothesis is a strict dg quasi-isomorphism zigzag over
that same period ring. No cohomology-only marking is accepted. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open HigherReconstruction.DiagonalDGA
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open NativeOddPhysicalRows31
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Grid.Sym.Power.Slice.Indexed LinearRoof
variable {k I J K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k]
  [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
set_option maxHeartbeats 1700000
set_option maxRecDepth 4100

theorem actualOriginalCanonicalFixedPeriodRight33
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (R : Palette k J)
    {W : ℕ} (hw : 1<W) (cf : Unsuspend.PropositionA5 A o P)
    (large : 3*((Fintype.card I:ℤ)+1)<(W:ℤ))
    {f : MvPowerSeries I k} {g : MvPowerSeries J k}
    (hf : f∈IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g∈IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    {a : I→MvPowerSeries I k} {b : J→MvPowerSeries J k}
    (ha : DiagonalMixed.Splits f a) (hb : DiagonalMixed.Splits g b) (da : Deep a) (db : Deep b)
    (d₀ : Bool)
    (z : ActualPeriodMarkedZigzag33
      (⟨model a d₀,KoszulModel.nativeActualPeriodicDG33 a d₀⟩ : ActualPeriodMarkedObject33 k)
      (⟨model b d₀,KoszulModel.nativeActualPeriodicDG33 b d₀⟩ : ActualPeriodMarkedObject33 k))
    (ku : FixedPeriodParityKellerInput33 k I J)
    (dr : ActualRelativeNativeDRPiZeroInput33 k I K) :
    Fintype.card I=Fintype.card J ∧
      ∃ e : MvPowerSeries J k ≃ₐ[k] MvPowerSeries I k,e g=f :=
  actualOriginalFixedPeriodKoszulZigzagRight33 A o P R hw cf large hf hg ha hb da db d₀
    (KoszulModel.nativeActualPeriodicDG33 a d₀) (KoszulModel.nativeActualPeriodicDG33 b d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 a d₀)
    (KoszulModel.nativeActualPeriodicDGCompatible33 b d₀) z ku dr

#print axioms actualOriginalCanonicalFixedPeriodRight33
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
