import HigherReconstruction.DiagonalSelectedTwCrossTable
import HigherReconstruction.OddRoofVertexContact

/-! Use only the named D–R π₀ theorem on the same centered even path. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
  {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Star.Analytic K k} {o : Weight.Labels I}
  {T : Palette k I} (R : Palette k J) {W : ℕ}
  {f : MvPowerSeries I k} {g : MvPowerSeries J k} {d : Bool}
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 225000
set_option maxRecDepth 8100

theorem contact_of_palette_piZero
    (hw : 1<W) (a : A5 A o T) (cos : Graph.COS41.{0,0} k)
    (dr : DR22 T o W)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (q : ((Cubic.selected A o T).geometry.family T).Cross
      ((Cubic.selected A o T).geometry.family R) f g d) :
    Polar.Contact f g := by
  obtain ⟨L,path,_⟩ := palette_of_A5 R a cos large hf hg q
  let C := Cubic.selected A o T
  have hW : 3 < W := by omega
  apply (C.flow hw).through_direct L dr (a.dg hw) (C.quasi hw) large hf hg
  rw [C.vertex hw hf hW,C.vertex hw (normalized_order L hg) hW]
  exact path

#print axioms contact_of_palette_piZero
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end
