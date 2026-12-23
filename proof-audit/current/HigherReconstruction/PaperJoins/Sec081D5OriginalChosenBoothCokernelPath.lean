import HigherReconstruction.D5GeoPointGerm
import HigherReconstruction.KEFrame
import HigherReconstruction.KIBRTV

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.FiniteQuotient
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open Ordered Odd ResidueDual ResidueDual.Series
universe u

attribute [local instance] Ordered.scalars tower
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.scalars local_ring noeth
attribute [local instance] addM baseM vecM scalars ambient compatible finiteM
attribute [local instance] MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

variable {K : Type u} [Field K] [CharZero K] {c : K}
  (T : MarkedData c) (base : Block.RootCondition K)
  {G : Cat.Perfect.{u,u+1} K}

-- Use the actual free projection of the standard presentation, in ordinary
-- endomorphism convention, rather than the central t=0 module.
variable (r : _root_.HigherReconstruction.PeifferBar.Adjoined.FreeComponent
    (k := K) (T := Local.BaseRing c) (M := T.M) (V := Local.BaseRing c × T.M)
    G (LinearEquiv.refl (Local.BaseRing c) (Local.BaseRing c × T.M)))
  (o : _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov
    (k := K) (S := _root_.HigherReconstruction.D5Contact.Formal.S K) (R := Local.BaseRing c)
    (_root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.equation c)
    r.sg r.Γ)

/-- The chosen factorization comes with its actual cokernel frame for T.M.
First use it to reach the image of T.M; then return to the target of the
same Booth arrow that starts at T.Q. No path and no identifications between
independently selected factorizations are input. -/
def originalChosenBoothCokernelPath22 : T.Path base r.endpoint :=
  r.fromReduced (o.atModule (T.chosen base).U.frame r.image)

-- These checks have exactly the same two endpoints as the preceding path.
example : Booth T.Q r.endpoint := r.booth
example : T.Q.Connective := T.canon_connective

#print axioms originalChosenBoothCokernelPath22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
