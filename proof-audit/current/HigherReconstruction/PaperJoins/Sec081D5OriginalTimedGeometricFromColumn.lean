import HigherReconstruction.D5GeoPointTime
import HigherReconstruction.D5GeoOrbitFrame
import HigherReconstruction.KEFrame
import HigherReconstruction.KIBRTV

/-! The one actual Booth component of the specified R-module assembles
the entire Geometric field; no second presentation at M, comparison
of enhanced categories, or generator assumption is supplied. -/
noncomputable section
set_option autoImplicit false
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic
open HigherReconstruction.PeifferBar HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.FiniteQuotient
open Simples
open FiniteQuotient.Standard PeifferLinear PeifferBridge TwoTerm
open GenericDoubleRoot Singular Transfer Transfer.GeometryMap Transfer.GeometryMap.Reduction
open Ordered Odd ResidueDual ResidueDual.Series

attribute [local instance] Ordered.scalars tower
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.scalars local_ring noeth
attribute [local instance] addM baseM vecM scalars ambient compatible finiteM nonzeroM no_free
attribute [local instance] MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] complete Adjoined.neActual Corner.finite Series.isLocal Series.isNoetherian
attribute [local instance] First.four isDomain
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 380000
variable {K : Type} [Field K] [CharZero K] {c : K}
  (T : MarkedData c) (base : Block.RootCondition K) {B : Cat.Perfect.{0,1} K}
  {V : Type} [AddCommGroup V] [Module (Local.BaseRing c) V] [Module.Finite (Local.BaseRing c) V]
  {e : V ≃ₗ[Local.BaseRing c] (Local.BaseRing c × T.M)}
  (r : _root_.HigherReconstruction.PeifferBar.Adjoined.FreeComponent
    (k := K) (T := Local.BaseRing c) (M := T.M) (V := V) B e)
  (o : _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov
    (k := K) (S := _root_.HigherReconstruction.D5Contact.Formal.S K) (R := Local.BaseRing c)
    (_root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.equation c)
    r.sg r.Γ)

/-- The left factor really has r.booth with its fixed target; the right
factor uses r.comparisonAt at Γ(T.M). The independent original ordinary
mark is retained in over, exactly as required by Timed, not inferred from
a choice of arrows or from equality of their cohomology dimensions. -/
def originalHcTimedGeometricFromColumn22
    (tr : NCCR.Transfer (presentation T.W)) (bc : bclInput T.W)
    (ar : T.AR base) (ld : T.TimeStacks base)
    (over : (T.showModel base
      (r.fromReduced (o.atModule (T.chosen base).U.frame r.image))).Over r.booth (T.canon base))
    (serre : Height.Serre (Formal.S K)) (iw : NCCR.IW.Criterion K) :
    Σ z : T.Timed base, Geometric B (z.side serre iw).nccr := by
  let z : T.Timed base := {
    transfer := tr
    bcl := bc
    L := r.endpoint
    booth := r.booth
    path := r.fromReduced (o.atModule (T.chosen base).U.frame r.image)
    over := over
    ar := ar
    dual := ld }
  exact ⟨z, {
    perf := r.perf
    sg := r.sg
    Γ := r.Γ
    image := r.image
    reps := r.reps
    free := r.free
    shifts := r.shifts
    cones := r.cones
    model := r.model
    f := r.f
    F := r.F
    Q := r.Q
    comparison := r.comparisonAt
    universal := r.universal
    keller := r.keller }⟩

#print axioms originalHcTimedGeometricFromColumn22
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.MarkedData
end
