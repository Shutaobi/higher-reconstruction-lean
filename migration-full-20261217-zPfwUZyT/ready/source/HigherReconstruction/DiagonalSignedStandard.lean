import HigherReconstruction.DiagonalSignedCoordinates
import HigherReconstruction.DiagonalPaintGlobal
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


open Characteristic.DiagonalBar.Paint.Signed

/-- Keller's comparison on small dg categories over a field, with
ordinary signed cohomology on one-object tables. `panels` retains the
full restriction/triangular comparison theorem and `dense` its
generator instance (Keller §§4.5–4.6). `graded` and `bracket` just fix
the cohomology and Gerstenhaber convention in that *same* model.
There is no reference here to a basis or a comparison isomorphism
with a coderivation model. -/
structure Standard (k : Type u) [Field k] where
  panels : Panels.{u,max u v,(max u v)+1} k
  graded : ∀ U : DiagonalDGA.Algebra.{u,max u v} k,
    Graded.{u,max u v,(max u v)+1} (panels.small.atCat (solo U))
  bracket : ∀ U, (graded U).Gerstenhaber
  dense : ∀ {A : Type (max u v)} [CommRing A] {p : Periodic A}
    (φ : k →+* A) (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F), (F.obj ()).val = K →
    (panels.across (C:=solo U) (D:=framed φ (Cones.Thick φ K)) F q).run.Bij


def Standard.uniform (S : Standard.{u,v} k) : Uniform.{u,v} k where
  panels := S.panels
  coordinates := fun {_ _ _ U} N => Graded.coordinates N (S.graded U) (S.bracket U)
  dense := S.dense

#print axioms Standard.uniform
#check Standard
#check Standard.graded
#check Standard.bracket

end Hoch
end HigherReconstruction.PointRecovery.Morita
end
