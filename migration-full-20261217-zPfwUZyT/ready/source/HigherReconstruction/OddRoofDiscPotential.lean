import HigherReconstruction.OddRoofDiscTransport
import HigherReconstruction.OddRoofDiscEquiv
/-! The same strict isomorphism as in the endpoint path gives both
the actual linear coordinate change, and the inverse period coefficient.
These identities have no analytic naturality hypothesis. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


open DiscChart LinearRoof
variable (P : Palette k I) (R : Palette k J) (Y : Graph.Network R)

theorem finite_potential {m : List R.S → Letters k R.S} {h : MvPowerSeries J k}
    (e : R.Potential m h) :
    P.Potential (Unary.Taylor.transfer (finiteLinear L P R) m) (changeVars (evenGL L) h) := by
  exact disc_transfer (finiteLinear L P R) (entries (evenGL L)) m P.axis R.axis
    P.u R.u h (finite_unit L P R) (gl_axis L P R) e

def normalized (h : MvPowerSeries J k) : MvPowerSeries I k :=
  ((evenScalar L)⁻¹).val • changeVars (evenGL L) h

theorem potential {h : MvPowerSeries J k}
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k) ^ 3) (e : Y.HKR₁ h) :
    P.Potential (transformed L P R Y) (-(normalized L h)) := by
  have z := finite_potential L P R (scaled_potentials (evenScalar L)⁻¹ Y h₃ e).1
  rw [map_neg,map_smul] at z
  exact z

theorem adjusted_potential {h : MvPowerSeries J k}
    (h₃ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k) ^ 3) (e : Y.HKR₁ h) :
    P.Potential (Smith.adjust P.g (transformed L P R Y)) (normalized L h) :=
  (P.opposite_disc _ _).mpr (potential L P R Y h₃ e)

theorem signed_substitution (B : Unary.Strict (oddWeights k I) (oddWeights k J))
    (h : MvPowerSeries J k) :
    normalized (downstairs B) h = ((lambda B)⁻¹^2).val • changeVars (oddGL B) h := by
  rw [normalized,same_GL,squared_period,inv_pow]

#print axioms finite_potential
#print axioms potential
#print axioms adjusted_potential
#print axioms signed_substitution
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
