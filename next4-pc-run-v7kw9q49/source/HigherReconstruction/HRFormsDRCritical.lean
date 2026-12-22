import HigherReconstruction.HRFormsDRAngular
import HigherReconstruction.HRFormsKanClasses

/-! Single nonlinear instance of the external DR Theorem 2.2 (arXiv:1407.6735).
This interface has no strict-leg or interval hypothesis. The weak equivalence
is required only as the Kan-target test on the constructed angular map. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
namespace Stage
namespace Shift.DR.FixedRoof
variable {M : ℤ} {j l : Side} {R : Module.End k (Arrays P)}

open Shift.Homogeneous.Simplex
open Simplicial

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
open Grid.Sym.Power.Slice.Indexed
open LinearRoof
universe z
variable {K : Type z} [Field K] [LinearOrder K]
variable {A : Star.Analytic K k}


abbrev TaylorEdge (T : Series P W) (hs : Swap T) (hc : Core T o) :=
  Whitehead.Weak (mcMap o T hs hc)

abbrev AngularEdge (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (hw : 1<W) (s : Seven (augment (Configuration.raw A o P)) o) :=
  TaylorEdge ((Cubic.selected A o P).flow hw)
    ((dg_iff _ _).mpr (selected_dg A o P hw s)).1
    ((dg_iff _ _).mpr (selected_dg A o P hw s)).2

/-- No contribution from the fixed/odd inclusion or the restriction. -/
abbrev AngularOnly (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (hw : 1<W) : Prop :=
  ∀ c : AngularCertificate A o P hw,
    TensorTest ((Cubic.selected A o P).flow hw) c.swap c.core →
      TaylorEdge ((Cubic.selected A o P).flow hw) c.swap c.core

theorem angular_weak_A5 (hw : 1<W) (a : Configuration.A5 A o P)
    (dr : AngularOnly A o P hw) :
    Whitehead.Weak (angularMC A o P hw ((seven_iff_A5 A o P).mpr a)) :=
  dr (angular_certificate_A5 A o P hw a) (tensor_test_A5 hw a)

#print axioms AngularOnly
#print axioms angular_weak_A5
end Shift.DR.FixedRoof
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
