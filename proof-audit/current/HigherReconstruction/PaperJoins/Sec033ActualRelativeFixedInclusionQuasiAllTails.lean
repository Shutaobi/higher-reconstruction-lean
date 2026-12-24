import HigherReconstruction.PaperJoins.Sec033ActualRelativeEvenOddDRFirstChainQuasi
import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction

/-! Relative fixed-to-odd inclusion is quasi on every positive original
filtered complex. Surjectivity uses the genuine original odd HKR
representative, which is fixed and balanced. Injectivity averages an
actual already balanced odd primitive. We do not apply the absolute
fixed-side DR result to a relative path. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.DiagonalTower
open PolyComparison PolyComparison.Flow
open scoped Classical
variable {k I K : Type} [Field K] [LinearOrder K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200

def actualRelativeFixedInclusionChain33 (P : Palette k I) (M r : ℤ) :
    Chain (relativeTargetComplex33 P .fixed M r) (relativeTargetComplex33 P .odd M r) where
  app _p := Submodule.inclusion (fun _ hx=>⟨tail_include P hx.1,hx.2⟩)
  comm _p _x := Subtype.ext rfl

theorem actualRelativeFixedInclusionQuasi33 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) {W : ℕ} (hw : 1<W) {r : ℤ} (hr : 1≤r) :
    Quasi (actualRelativeFixedInclusionChain33 P (W:ℤ) r) := by
  constructor
  · intro n y hy
    have hc : dAt P .odd (n+1+1) y.val=0 := congrArg Subtype.val hy
    obtain ⟨x,hx,he,t,ht,htb,eq⟩ := actualRelativeOddFirst_lift33 A o P hw hr
      y.property.1 y.property.2 hc
    have F := actualRelativeOddFirst_properties33 A o P hw hr hx he
    refine ⟨⟨_,F.1,F.2.1⟩,Subtype.ext F.2.2.1,⟨t,?_,htb⟩,?_⟩
    · change t∈tail P .odd (W:ℤ) r (n+1)
      simpa only [show n+1+1-1=n+1 by omega] using ht
    · apply Subtype.ext
      simpa only [show n+1+1-1=n+1 by omega] using eq
  · rintro n x _ ⟨w,hw'⟩
    let q : relativeTargetTail33 P .fixed (W:ℤ) r (n+1) :=
      ⟨avg w.val,tail_avg P w.property.1,periodBalanced_avg33 w.property.2⟩
    refine ⟨q,Subtype.ext ?_⟩
    have e : dAt P .odd (n+1) w.val=x.val := congrArg Subtype.val hw'
    have h := congrArg avg e
    have hf : Fixed x.val := mem_fixed.mp x.property.1.1.2
    change avg (δ (dg₁ P) (n+1) w.val)=avg x.val at h
    rw [avg_δ,avg_of_fixed hf] at h
    exact h

#print axioms actualRelativeFixedInclusionChain33
#print axioms actualRelativeFixedInclusionQuasi33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
