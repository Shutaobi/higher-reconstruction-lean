import HigherReconstruction.D5GeoPointEquation
import HigherReconstruction.KJBase
import HigherReconstruction.PaperJoins.Sec081D5OriginalChosenBoothCokernelPath

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.Periodic
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open HigherReconstruction.Characteristic.K.HExt.Polar
open HigherReconstruction.PointRecovery.Morita

attribute [local instance] First.four
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type} [Field K] [CharZero K]

/-- This particular presentation uses exactly the original quotient map, not
a choice of formal coordinates on an isomorphic germ. -/
theorem First.originalHcOrlovQuotientRead22 (c : K) (s : Formal.S K) :
    _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four.π (First.germ c) s = Ideal.Quotient.mk (Local.equation c) s := rfl

/-- Reuse the two actual models, embeddings, Orlov equivalence and its
ordinary cokernel normalization.  In the cokernel field the quotient action
is the action descended through the same map appearing in the preceding lemma. -/
def First.originalHcOrlovFromSameModels22 (c : K) (Y : Cat.World.{0,1} K)
    (γ : ∀ (N : Type) [AddCommGroup N] [Module (Local.BaseRing c) N]
       [Module.Finite (Local.BaseRing c) N], Y.O)
    (p : Models (First.germ c) Y γ) :
    Fibre.MF.ProbeModel.Orlov (k := K) (S := Formal.S K) (R := Local.BaseRing c)
      (Moment.Transfer.GeometryMap.Reduction.equation c) Y γ where
  matrix := p.matrix.model
  singular := p.singular.model
  start := p.matrix.includeFree
  finish := p.includeΓ
  compare := (Route.identityLeg p.singular.model).trans
    (p.orlov.forward (BRTV.affine (First.germ c).nz))
  cokernel := fun U =>
    ⟨_, p.module ((BRTV.Fibre.ofEquiv (First.germ c).coords).cokernel U),
      p.coker (BRTV.affine (First.germ c).nz) U⟩

namespace Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.FiniteQuotient
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open Ordered Odd ResidueDual ResidueDual.Series
attribute [local instance] Ordered.scalars tower
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.scalars local_ring noeth
attribute [local instance] addM baseM vecM scalars ambient compatible finiteM
attribute [local instance] MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

/-- This consumes the very same finite-module image functor as the free Booth
component; neither an unrelated model of the singularity category nor a
separately postulated Orlov object is sufficient or used. -/
def originalChosenBoothFromSameModels22 {c : K}
    (T : MarkedData c) (base : Block.RootCondition K) {G : Cat.Perfect.{0,1} K}
    (r : _root_.HigherReconstruction.PeifferBar.Adjoined.FreeComponent
      (k := K) (T := Local.BaseRing c) (M := T.M) (V := Local.BaseRing c × T.M)
      G (LinearEquiv.refl (Local.BaseRing c) (Local.BaseRing c × T.M)))
    (p : Models (First.germ c) r.sg r.Γ) : T.Path base r.endpoint :=
  originalChosenBoothCokernelPath22 T base r
    (First.originalHcOrlovFromSameModels22 c r.sg r.Γ p)

#print axioms First.originalHcOrlovQuotientRead22
#print axioms First.originalHcOrlovFromSameModels22
#print axioms originalChosenBoothFromSameModels22
end Moment.Disk.MarkedData
end HigherReconstruction.D5Contact.Formal.Geometry
end
