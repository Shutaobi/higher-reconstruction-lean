import HigherReconstruction.HHAngularCFA5
/-! Only the selected angle chart, one label order on each source,
and the named local Stokes input are used. The same actual ground
template list is used on both sides, independently of dimension. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open PolyComparison.Flow
namespace Motion
variable {P : Palette k I} {J : Type}
open HigherReconstruction.BarCoderivation MvPolynomial
open Weight (Key)

variable {n W : ℕ} {R : Grid.Table P}
open PolyComparison
namespace Stokes
open Finset
namespace Configuration

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.BarCoderivation
variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

/-- Source- and label-independent geometry. -/
def family : Geometry K k where
  rows m := (Cubic.catalogue k m).map (fun D => D.template A.volumes)

theorem same : (Cubic.selected A o P).geometry = family A := rfl

variable {A o P}
namespace A5
variable (h : A5 A o P)
include h

theorem dg (hw : 1 < W) :
    ((Cubic.selected A o P).flow hw).DG o :=
  (Cubic.selected A o P).all_dg ((polynomial_iff A o P).mp h) hw

theorem mc (hw : 3 < W) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3,
      MC P .even (W:ℤ) (evenPoint P (((family A).family P).actual f)) :=
  (Cubic.selected A o P).mc_direct ((polynomial_iff A o P).mp h) hw

theorem comparison (hw : 1 < W) (dr : DR22 P o W) :
    Function.Bijective
      ((Cubic.selected A o P).direct hw ((polynomial_iff A o P).mp h) dr).pi₀ :=
  (Cubic.selected A o P).direct_bijective _ _ _

variable {J' : Type} [Fintype J'] [DecidableEq J'] (Q : Palette k J')
    {f : MvPowerSeries I k} {g : MvPowerSeries J' k}

theorem contact (dr : DR22 P o W)
    (L : Unary.Strict (evenWeights k I) (evenWeights k J'))
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    (p : Linked P Q (((family A).family P).actual f)
      (((family A).family Q).actual g) (W:ℤ) L) : Polar.Contact f g :=
  (Cubic.selected A o P).direct_of_linked ((polynomial_iff A o P).mp h)
    dr Q L hf hg large p

#print axioms same
#print axioms dg
#print axioms mc
#print axioms comparison
#print axioms contact
end A5
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
