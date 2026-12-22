import HigherReconstruction.HRFormsDRCritical
import HigherReconstruction.HRFormsLineActual
import HigherReconstruction.HRFormsAgreement
import HigherReconstruction.HRFormsKanLinks

/-! No strict weak equivalences occur in this selected even-vertex path.
The terminal argument uses only the single nonlinear Kan-target test. -/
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


theorem taylor_links (T : Series P W) (hs : Swap T) (hc : Core T o) (r : TaylorEdge T hs hc)
    (x y : Left o W k) :
    (weighted k o W).Linked x y ↔
      (arrays P .even (W:ℤ)).Linked (push T hs hc x) (push T hs hc y) :=
  Whitehead.weak_links (Simplicial.vectors (srcPoints (k:=k) o) srcArcs)
    (Simplicial.hochschild (tgtPoints P (W:=W)) (tgtArcs (W:=W)))
    (mcMap o T hs hc) (push T hs hc)
    (fun u => Subtype.ext (agrees T hs hc u).symm) r x y

theorem taylor (T : Series P W) (hs : Swap T) (hc : Core T o)
    (r : TaylorEdge T hs hc) (x y : Left o W k) :
    Joined P .even (W:ℤ) (T.star x.val) (T.star y.val) ↔
      Weight.Connected o W x.val y.val := by
  have c : (sourceEq o W k).r x y ↔
      Quotient.mk (sourceEq o W k) x = Quotient.mk (sourceEq o W k) y :=
    ⟨Quotient.sound,Quotient.exact⟩
  exact (arrays_iff (push T hs hc x) (push T hs hc y)).trans
    ((taylor_links T hs hc r x y).symm.trans ((weighted_iff x y).symm.trans
      (c.trans (component_iff x y))))

/-- Direct branch for an even endpoint, including one obtained by
restricting a fixed odd representative. Only the angular instance is used. -/
theorem contact_of_angular {J : Type} [Fintype J] [DecidableEq J]
    (L : Unary.Strict (evenWeights k I) (evenWeights k J))
    (hw : 1<W) (a : Configuration.A5 A o P)
    (dr : AngularOnly A o P hw)
    (large : 3*((Fintype.card I:ℤ)+1) < (W:ℤ))
    {f : MvPowerSeries I k} {h : MvPowerSeries J k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    (hh : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries J k)^3)
    (path : Joined P .even (W:ℤ)
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual f))
      (evenPoint P (((Cubic.selected A o P).geometry.family P).actual (normalized L h)))) :
    Polar.Contact f h := by
  have hW : 3 < W := by omega
  let c := angular_certificate_A5 A o P hw a
  have picture := tensor_test_A5 hw a
  let x : Left o W k := ⟨Weight.source f, Weight.source_point o hW hf⟩
  let y : Left o W k :=
    ⟨Weight.source (normalized L h), Weight.source_point o hW (normalized_order L hh)⟩
  let T := (Cubic.selected A o P).flow hw
  have hx := ((Weight.point_iff o x.val).mp x.property).1
  have hy := ((Weight.point_iff o y.val).mp y.property).1
  rw [(evaluation_iff T hx _).mp (selected_evaluation A o P hw hW hf),
      (evaluation_iff T hy _).mp (selected_evaluation A o P hw hW (normalized_order L hh))] at path
  exact manuscript_contact L (o:=o) (W:=W) hw
    ((taylor T c.swap c.core (dr c picture) x y).mp path)

#print axioms taylor_links
#print axioms taylor
#print axioms contact_of_angular
end Shift.DR.FixedRoof
end Stage
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
end
