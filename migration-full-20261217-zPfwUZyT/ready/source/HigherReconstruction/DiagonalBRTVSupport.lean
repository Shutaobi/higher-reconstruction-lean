import HigherReconstruction.HHPeriodTakahashi
import HigherReconstruction.DiagonalBRTVExact
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Slice
open HigherReconstruction.Periodic (Cat)
variable {A : Type u} [CommRing A] {p : Periodic A}
    {φ : k →+* A} {U V K : Probe A p} {O : Type (u+1)}
    {L : Cat.{u} O} [Cat.Enriched k L] {B : Cat.DG k L} {X Y Z T : O}
    {r : Route (factors p φ) B.world.enhancement} {P : O → Prop}
set_option maxRecDepth 4500

namespace ExactTriangles
variable (E : ExactTriangles r)
include E

/-- Every finite cone expression built from the framed stabilization
is sent into every thick class containing the chosen marked object.
In particular the equivalence need not choose strict images of shifts. -/
theorem sends_thick (mark : r.carries K T) (hx : r.carries U X)
    (h : Cones.Thick φ K U) : L.thickOf T X := by
  intro P t b
  induction h generalizing X with
  | start => exact stable t hx mark (Table.GrSplit.self _ _) b
  | @shift U n _ ih =>
    obtain ⟨Y,hy⟩ := r.total.1 U
    exact stable t hx hy (shift_gr φ U n) (ih hy)
  | @extension U V e _ _ ih jh =>
    obtain ⟨Y,hy⟩ := r.total.1 U
    obtain ⟨Y',hy'⟩ := r.total.1 (U.shift (-1))
    obtain ⟨Z,hz⟩ := r.total.1 V
    obtain ⟨_,_,_,tr⟩ := E.sends e hy' hz hx
    exact t.cone tr (stable t hy' hy (shift_gr φ U (-1)) (ih hy)) (jh hz)
  | @summand U V e _ ih =>
    obtain ⟨Y,hy⟩ := r.total.1 U
    exact stable t hx hy (n:=0) e (ih hy)

/-- Replete image of the actual finite cone closure, in the reverse
direction. The graded splitting uses a signed matrix shift. -/
theorem image :
    L.Thick (fun Y => ∀ U, r.carries U Y → Cones.Thick φ K U) := by
  constructor
  · intro X Y s i p hi hp e py V hv
    obtain ⟨U,hu⟩ := r.total.2 Y
    exact thick_of_gr φ ((gr_iff hv hu s).mpr ⟨i,hi,p,hp,e⟩) (py U hu)
  · intro X Y Z a b c tr px py W hw
    obtain ⟨U,hu⟩ := r.total.2 X
    obtain ⟨V,hv⟩ := r.total.2 Y
    obtain ⟨e,he⟩ := E.lifts tr hu hv
    exact same hw he (.extension e (.shift 1 (px U hu)) (py V hv))

theorem iff_thick (mark : r.carries K T) (hx : r.carries U X) :
    Cones.Thick φ K U ↔ L.thickOf T X :=
  ⟨E.sends_thick mark hx,fun h =>
    h _ (E.image (K:=K)) (fun _ a => same a mark .start) U hx⟩

/-- Derived, not postulated, restriction to the two generated
subcategories. No preservation of the Laurent period is used. -/
theorem restricted (mark : r.carries K T) :
    Nonempty (Route (framed φ (Cones.Thick φ K)) (B.full (L.thickOf T)).world.enhancement) :=
  Slice.restrict r (Cones.Thick φ K) (L.thickOf T) (fun _ _ h => E.iff_thick mark h)

#print axioms sends_thick
#print axioms image
#print axioms iff_thick
#print axioms restricted

end ExactTriangles
end Slice
end HigherReconstruction.PointRecovery.Morita
end
