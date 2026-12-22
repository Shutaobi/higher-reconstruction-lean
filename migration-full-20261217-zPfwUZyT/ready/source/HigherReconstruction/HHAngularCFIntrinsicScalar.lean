import HigherReconstruction.HHAngularCFIntrinsicSeven
import HigherReconstruction.DiagonalAngularCFScalarOrdered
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



namespace Cross
namespace Matrix
namespace Intrinsic
open Grid.Sym Grid.Sym.Power Grid.Sym.Power.Slice
open Unsuspend (susp ordinaryBrace gersten)


open Unsuspend.Scalar (palette)
variable {F : Type} [Field F] [LinearOrder F] [CharZero F]

def preferred : SlotOrders := fun _ _ s => frame s
theorem preferred_order : Orders preferred := fun _ _ s => edges_frame s

/-- The external theorem port. For the intended application F is ℝ,
the chart scalar map is the identity, τ=2π and the chart functional
is the actual angle-form integral; the algebraic chart package alone
is NOT claimed to imply this identity. Kinematic graph and tensor
conventions are already fixed, including the zero-aerial product. -/
def NormalizedInput (A : Star.Analytic F F) (o : Weight.Labels I) : Prop :=
  A.scalar = RingHom.id F ∧
  Equation7 (measured A o (palette (k:=F) o) preferred) o

theorem arbitrary_order (A : Star.Analytic F F) (o : Weight.Labels I)
    (h : NormalizedInput A o) {L : SlotOrders} (hl : Orders L) :
    Equation7 (measured A o (palette (k:=F) o) L) o :=
  (selected A o _ hl).mpr ((selected A o _ preferred_order).mp h.2)

/-- Pass only the normalized real polynomial identity through one
coefficient homomorphism. The two realizations use the same chart
and the same oriented exterior basis order. -/
theorem complexify (f : F →+* k) (A : Star.Analytic F F) (o : Weight.Labels I)
    (h : NormalizedInput A o) :
    A5 (A.changeScalar f) o (palette (k:=k) o) :=
  Unsuspend.Scalar.measured_A5_change o f A
    ((proposition A o _ preferred_order).mp h.2)

theorem complexify_matrix (f : F →+* k) (A : Star.Analytic F F) (o : Weight.Labels I)
    (h : NormalizedInput A o) {L : SlotOrders} (hl : Orders L) :
    Equation7 (measured (A.changeScalar f) o (palette (k:=k) o) L) o :=
  (selected _ o _ hl).mpr (complexify f A o h)

#print axioms preferred_order
#print axioms arbitrary_order
#print axioms complexify
#print axioms complexify_matrix
end Intrinsic
end Matrix
end Cross
end Configuration
end Stokes
end Motion
end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
