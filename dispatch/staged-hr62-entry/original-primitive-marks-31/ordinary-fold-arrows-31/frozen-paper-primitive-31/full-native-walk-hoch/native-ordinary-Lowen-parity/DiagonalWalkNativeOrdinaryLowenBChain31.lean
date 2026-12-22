import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenB31
import HigherReconstruction.DiagonalWalkNativeHochArityGaugeBrace31
import HigherReconstruction.DiagonalWalkNativeLowenJacobiOnly31

/-! The original δ = −[μ,−] becomes the standard suspended
ordinary Lowen d = [b,−] under internal parity. This is compatible
with the original marked arity-zero unit and full restriction. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y : S} {p n : ℤ}
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 155000

theorem nativeOrdinaryLowenB_differential31 {f : TermsAt L (p+1)} (hf : Multilinear f)
    (w : Walk L x y) (h : w.deg+((p+1)+1)=n) :
    nativeHochArityGauge31 (nativeTermsDiff31 f) w h=
      commutator (nativeOrdinaryLowenB31 L) (nativeHochArityGauge31 f) w (by omega) := by
  let A := nativeStructure31 L
  let B := nativeHochArityGauge31 A
  let g := nativeHochArityGauge31 f
  have hh : w.deg+(1+p+1)=n := by omega
  let s := (p+1)+1-(nativeHochWalkLength31 w : ℤ)
  have hA : Multilinear A := nativeStructure31_multilinear L
  have hg : Multilinear g := nativeHochArityGauge_multilinear31 hf
  have hs : 1+p+1-(nativeHochWalkLength31 w : ℤ)=s := by dsimp only [s];omega
  have hComm : commutator B g w hh=twist s (commutator A f w hh) := by
    have H := nativeHochArityGauge_comm31 (g:=f) hA hf w hh
    change commutator B g w hh=twist (1+p+1-(nativeHochWalkLength31 w : ℤ)) (commutator A f w hh) at H
    rw [hs] at H
    exact H
  calc
    _ = twist s (-commutator A f w hh) :=
      congrArg (twist s) (nativeTermsDiff_mu_read31 f hf w h)
    _ = -twist s (commutator A f w hh) := nativeTwist_neg31 s _
    _ = -commutator B g w hh := congrArg Neg.neg hComm.symm
    _ = _ := (nativeCommNegLeft31 B hg w hh).symm

#print axioms nativeOrdinaryLowenB_differential31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
