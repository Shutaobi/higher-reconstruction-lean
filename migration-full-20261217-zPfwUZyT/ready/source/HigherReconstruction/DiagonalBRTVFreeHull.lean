import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalBRTVShift
import HigherReconstruction.DiagonalBRTVCompare
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} {φ : k →+* A}
    {K U : Probe A p}

theorem to_hull (h : Cones.Thick φ K U) : (factors p φ).dg.Hull K U := by
  induction h with
  | start => exact .base
  | shift n _ ih => exact .summand (shift_gr φ _ n) ih
  | @extension U V e _ _ ih jh =>
    exact .cone ((Regrade.down U).cone φ e) (.summand (shift_gr φ _ (-1)) ih) jh
  | summand e _ ih => exact .summand (n:=0) e ih

theorem from_hull (h : (factors p φ).dg.Hull K U) : Cones.Thick φ K U := by
  induction h with
  | base => exact .start
  | summand e _ ih => exact thick_of_gr φ e ih
  | cone e _ _ ih jh =>
    obtain ⟨c,hc⟩ := e
    obtain ⟨m⟩ := FromTest.comparison_match c hc
    exact thick_of_gr φ (n:=0) ⟨Table.degreeZero m.g,Table.degreeZero m.f,m.fg⟩
      (.extension (FromTest.ext c) (.shift 1 ih) jh)

theorem intrinsic {D : Category.{u,v,v+1} k}
    (r : Route (factors p φ) D) {T : D.Obj} (hk : r.carries K T) :
    Nonempty (Route (framed φ (Cones.Thick φ K)) (D.hull T)) :=
  restrict r (Cones.Thick φ K) (D.dg.Hull T) (fun _ _ hx =>
    Iff.trans ⟨to_hull,from_hull⟩ (r.hull_iff hk hx))

#print axioms to_hull
#print axioms from_hull
#print axioms intrinsic
end Slice
end HigherReconstruction.PointRecovery.Morita
end
