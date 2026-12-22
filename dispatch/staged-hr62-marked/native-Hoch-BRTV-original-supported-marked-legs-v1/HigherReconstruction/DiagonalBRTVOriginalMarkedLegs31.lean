import HigherReconstruction.DiagonalBRTVChartMarkedResidueHull31
import HigherReconstruction.DiagonalSignedRecovery

/-! Choose the two actual BRTV chart legs together with their marks.
The middle OnPerfect route is not marked. This distinguishes the
geometrically named chosen residue legs from an arbitrary element of
a Nonempty route type. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet BRTV
universe u v w
variable {k : Type u} [Field k] [CharZero k]
  {I I' : Type u} {J : Type v} {J' : Type w} [Fintype I] [DecidableEq I]
  [Fintype I'] [DecidableEq I'] [Fintype J] [Fintype J']
  (A : Split k I J) (B : Split k I' J')
  {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
set_option maxRecDepth 5800
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 170000

structure OriginalMarkedLegs31 (S : Singularity k R₀) (T : Singularity k R₁) where
  leftChart : Route A.normalized.chart.geometry S.supported
  leftMark : leftChart.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 S)
  middle : Route S.supported T.supported
  rightChart : Route B.normalized.chart.geometry T.supported
  rightMark : rightChart.carries B.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 T)

variable {A B} {S : Singularity k R₀} {T : Singularity k R₁}

def OriginalMarkedLegs31.composite (Q : OriginalMarkedLegs31 A B S T) :
    Route A.normalized.chart.geometry B.normalized.chart.geometry :=
  (Q.leftChart.trans Q.middle).trans Q.rightChart.symm

def originalMarkedLegs31
    {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e S) (V : Singularity.Comparison B e' T)
    (p : OnPerfect S.supported T.supported) : OriginalMarkedLegs31 A B S T :=
  let l := U.restrict_carries_chart_point31 nz
  let r := V.restrict_carries_chart_point31 nz'
  ⟨Classical.choose l,Classical.choose_spec l,p.descend (U.eligible nz) (V.eligible nz'),
    Classical.choose r,Classical.choose_spec r⟩

theorem originalRecoverThroughMarkedLegs31
    (s : A.o.isSome = true ∨ B.o.isSome = true → ∃ a : k, a*a = -1)
    (H : Hoch.Standard.{u,u} k) (Q : OriginalMarkedLegs31 A B S T) :
    A.normalized.Recovered B.normalized :=
  A.recover_uniform B s H.uniform Q.composite

#print axioms OriginalMarkedLegs31.composite
#print axioms originalMarkedLegs31
#print axioms originalRecoverThroughMarkedLegs31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
