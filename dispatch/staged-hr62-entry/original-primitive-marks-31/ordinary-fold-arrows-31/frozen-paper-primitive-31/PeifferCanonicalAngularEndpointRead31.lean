import HigherReconstruction.HHAngularGraphDirect
import HigherReconstruction.PeifferAngularContact
import HigherReconstruction.PeifferPureCFProgram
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
open LinearRoof
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.DiagonalMixed

variable [LinearOrder K]
namespace Charts
variable (C : Charts K P) (hw : 1 < W) (h : C.PolynomialIdentity) (dr : DR22 P C.labels W)
variable {J' : Type} [Fintype J'] [DecidableEq J'] (Q : Palette k J')
  (L : Unary.Strict (evenWeights k I) (evenWeights k J'))
  {f : MvPowerSeries I k} {g : MvPowerSeries J' k}

/-- Use the actual same series at both ends; the second comparison
is witnessed by reflexivity after its literal endpoint readback. -/
theorem direct_endpointRead31 (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hg : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries J' k)^3) :
    EndpointRead (C.direct hw h dr) L ((C.geometry.family P).actual f)
      ((C.geometry.family Q).actual g) f g := by
  refine ⟨C.direct_origin hw h dr hW hf,?_⟩
  exact (congrArg (fun z =>
    Relation.EqvGen (Edge P .even (W:ℤ)) z
      ((C.direct hw h dr).vertex (Weight.source (LaurentRoof.normalized L g))))
    (C.direct_target hw h dr Q L hW hg).symm).mp (Relation.EqvGen.refl _)

/-- The same actual chart's pure cubic identity, not a second
Cattaneo–Felder chart chosen independently of its mixed series. -/
theorem direct_pureA431 (h : C.PolynomialIdentity) : (C.geometry.family P).A4 := by
  let N : ℕ := 3 * (Fintype.card I + 1) + 1
  have big : 3 * ((Fintype.card I : ℤ) + 1) < (N : ℤ) := by dsimp [N]; omega
  have big' : 3 < N := by dsimp [N]; omega
  exact C.program.pure_a4_of_mc big (C.mc_direct h big')

#print axioms direct_endpointRead31
#print axioms direct_pureA431
end Charts
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
