import HigherReconstruction.DiagonalPaintCoordinates
import HigherReconstruction.DiagonalSupportThick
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


namespace Hoch
universe r s t
variable {T : Type s} {L : Table.{u,v,w} k S} {M : Table.{u,v,s} k T}


open Table.Walk
open Characteristic.DiagonalBar
open Characteristic.DiagonalBar.Paint.MonoObject

/-- Uniform input for one size. This concerns *every* k-linear category
and every dg algebra in a homogeneous frame, not a chosen route or
even a specific hypersurface. `panels` is the ordinary graded Lie
restriction theorem for full inclusions with Keller's triangular
comparison. `coordinates` records the ordinary one-object representation
of that theory on the actual signed basis comparison. `dense` is
only the special case of Keller's dense-subcategory theorem on
the full inclusion of the generator in its actual thick closure.

Reference for graph/density: B. Keller, "Derived invariance of higher
structures on the Hochschild complex", §§4.5–4.6. The coordinate
convention is deliberately kept separate from those theorems. -/
structure Uniform (k : Type u) [Field k] where
  panels : Panels.{u,max u v,(max u v)+1} k
  coordinates : ∀ {A : Type (max u v)} {g : A → ℤ} {D : Characteristic.RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U),
    Coordinates (panels.small.atCat (solo U)) N
  dense : ∀ {A : Type (max u v)} [CommRing A] {p : Periodic A}
    (φ : k →+* A) (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F), (F.obj ()).val = K →
    (panels.across (C:=solo U) (D:=framed φ (Cones.Thick φ K)) F q).run.Bij

#check Uniform
#check Uniform.coordinates
#check Uniform.dense

end Hoch
end HigherReconstruction.PointRecovery.Morita
end
