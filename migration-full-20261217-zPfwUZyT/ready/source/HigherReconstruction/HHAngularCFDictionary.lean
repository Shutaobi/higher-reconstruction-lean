import HigherReconstruction.HHAngularCFApplication
import HigherReconstruction.OddRoofCFMatch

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


namespace Unsuspend
variable {S : Type} (g : S → ℤ)


variable [LinearOrder K] (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)

theorem bilateral : Matches o (Grid.CFSource.B o k) := Grid.CFSource.match_entry o k

theorem source_period (i j t : Key I) (h : t ∈ support (Grid.CFSource.B o k) i j) :
    t.r = i.r+j.r := by
  rw [support_eq (bilateral (k:=k) o)] at h
  exact Ordinary.pair_tag (k:=k) o i j t h

theorem source_polynomial (i j t : Key I) (hi : 0 ≤ i.r) (hj : 0 ≤ j.r)
    (h : t ∈ support (Grid.CFSource.B o k) i j) : 0 ≤ t.r :=
  (source_period o i j t h).symm ▸ add_nonneg hi hj

/-- Published input, specialized to the polynomial subdomain:
the polarized identity (7) for the explicitly computed (9).
Only evaluation of tensors on the stated monomials is needed.
Use this as a citation only at the actual real chart, with the actual
angle density and normalization and its scalar extension. -/
def PropositionA5 : Prop := Seven (Grid.CFSource.B o k) (component A o P)

theorem dictionary : PropositionA5 A o P ↔ A5 A o P :=
  application A o P (bilateral o)

theorem no_extra (hw : 1 < W) :
    PropositionA5 A o P ↔
      Polynomial hw (Grid.Sym.average (row9 o P A.volumes)) (Grid.CFSource.B o k) :=
  (dictionary A o P).trans (reference A P hw (bilateral o)).symm

variable {A o P} (h : PropositionA5 A o P)
include h

theorem all_dg (hw : 1 < W) :
    ((Cubic.selected A o P).flow hw).DG o :=
  A5.dg ((dictionary A o P).mp h) hw

theorem all_mc (hw : 3 < W) :
    ∀ f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3,
      MC P .even (W:ℤ) (evenPoint P (((family A).family P).actual f)) :=
  A5.mc ((dictionary A o P).mp h) hw

#print axioms bilateral
#print axioms source_period
#print axioms source_polynomial
#print axioms dictionary
#print axioms no_extra
#print axioms all_dg
#print axioms all_mc
end Unsuspend
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
