import HigherReconstruction.DiagonalBRTVCoh
import HigherReconstruction.DiagonalBRTVIdentity
import HigherReconstruction.DiagonalBRTVSupport
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


/-- The selected quotient functor on degree-zero coherent objects and
ordinary module maps. This is the interface needed for PV's explicit
map; it alone does not axiomatize the dg singularity category. -/
structure Projection (R : Type u) [CommRing R] [Algebra k R] (S : Category.{u,u,u+1} k) where
  atModule : Coh R → S.Obj
  fromMap : ∀ {M N : Coh R}, (M.M →ₗ[R] N.M) →+ S.dg.Hom (atModule M) (atModule N) 0
  scalar : ∀ {M N : Coh R} (a : k) (f : M.M →ₗ[R] N.M),
    fromMap (algebraMap k R a • f) = a • fromMap f
  one : ∀ (M : Coh R), fromMap (M:=M) (N:=M) LinearMap.id = S.dg.ident (atModule M)
  mul : ∀ {M N T : Coh R} (f : M.M →ₗ[R] N.M) (g : N.M →ₗ[R] T.M),
    fromMap (g.comp f) = S.dg.comp (zero_add 0) (fromMap g) (fromMap f)

abbrev free (F : P k I) : Category.{u,u,u+1} k :=
  Slice.factors (curvature F) (algebraMap k (P k I))

/-- A presentation of the idempotent completion by finite projective
matrix factorizations, after restriction to k. No assumption that
the raw model itself is idempotent complete. -/
structure Matrices (F : P k I) where
  model : Category.{u,u,u+1} k
  includeFree : (free F).dg.Embedding model.dg
  dense : ∀ y, ∃ x, model.dg.Split y (includeFree.obj x)

namespace Matrices
variable (M : Matrices F)

/-- Karoubi-completeness of the raw model is a separate issue over
the complete local base. -/
def raw (hc : Table.Karoubi.closed (free F).dg) : Route (free F) M.model :=
  .forward (Table.Karoubi.equivalence M.includeFree hc M.dense)

omit [Fintype I] [DecidableEq I] in
theorem raw_at (hc : Table.Karoubi.closed (free F).dg) (V : (free F).Obj) :
    (M.raw hc).carries V (M.includeFree.obj V) := ⟨Table.Match.refl _ _⟩

#print axioms raw
#print axioms raw_at
end Matrices
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
