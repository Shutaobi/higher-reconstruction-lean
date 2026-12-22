import HigherReconstruction.DiagonalBRTVImageRetract
import HigherReconstruction.DiagonalBRTVCompareMap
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

namespace Table
variable {J : Type w} {L : Table.{u,v,w} k J} {M : Table.{u,v,w} k S}
    {X Y Z T : S}
open ConeTransport

namespace Embedding
variable (F : L.Embedding M) (q : L.Cones) (r : M.Cones)
    (gen : ∀ X, M.Span F.obj X)
include q r gen

/-- A true cone between images comes from a cone in the source.
The candidate in the ambient table is first tested **only** on the
given generating family. Its agreement on all objects is deduced,
not supplied as an exactness hypothesis on F. -/
theorem image_cone {x y : J} (c : M.Test (F.obj x) (F.obj y) Z) (hc : c.represents) :
    F.image Z := by
  obtain ⟨f,a,ha⟩ := Test.lift0 F.arrow (X:=x) (Y:=y) c.f
  obtain ⟨z,t,ht,zt⟩ := q x y f
  subst f
  let d := t.push F.arrow
  let m : M.Test (F.obj x) (F.obj y) (F.obj z) := ⟨d.f,d.i,d.h,d.dh⟩
  have qa : ∀ j, Quasi (m.check (F.obj j)) := (t.push_iff F.arrow).mpr zt
  have e : m.f.val + d₁ (M.hom (F.obj x) (F.obj y)) a = c.f.val := ha
  have ea : c.f.val + d₁ (M.hom (F.obj x) (F.obj y)) (-a) = m.f.val := by
    rw [← e,show d₁ (M.hom (F.obj x) (F.obj y)) (-a) =
      -d₁ (M.hom (F.obj x) (F.obj y)) a from map_neg _ _,add_neg_cancel_right]
  obtain ⟨g,hg⟩ := (c.move m.f (-a) ea).compare m rfl ((c.move_iff _ _ ea).mpr hc)
  obtain ⟨u⟩ := Span.detect r gen g (fun j => hg _ (qa j))
  exact ⟨z,⟨u.rev⟩⟩

theorem of_cone (e : M.IsCone X Y Z) (hx : F.image X) (hy : F.image Y) :
    F.image Z := by
  obtain ⟨x,m⟩ := hx
  obtain ⟨y,t⟩ := hy
  let p := Route.identityLeg (Category.mk S M)
  have h : M.IsCone (F.obj x) (F.obj y) Z :=
    (p.cone (X:=F.obj x) (Y:=F.obj y) (Z:=Z) (U:=X) (V:=Y) (W:=Z)
      m t ⟨Match.refl M Z⟩).mpr e
  obtain ⟨c,hc⟩ := h
  exact F.image_cone q r gen c hc

theorem dense (s : L.Shifts) (h : Karoubi.closed L) (X : S) : F.image X := by
  induction gen X with
  | base j => exact ⟨j,⟨Match.refl _ _⟩⟩
  | summand e _ ih => exact F.of_gr h s e ih
  | cone e _ _ ih jh => exact F.of_cone q r gen e ih jh

#print axioms image_cone
#print axioms of_cone
#print axioms dense
end Embedding
end Table
end HigherReconstruction.PointRecovery.Morita
end
