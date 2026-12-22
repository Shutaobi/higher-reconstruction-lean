import HigherReconstruction.HPFixed
import HigherReconstruction.HMModels
import HigherReconstruction.D5GeoExhibitMark

/-!
# Keep the actual surface conjugator while changing the threefold dg chart
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular
open Ordered Odd ResidueDual ResidueDual.Series Transfer
attribute [local instance] Ordered.scalars tower
open HigherReconstruction.HHPrimitive.COS HigherReconstruction.Periodic PeriodFold
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
open HHPrimitive Simples Fibre.MF
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg
  Exhibit.ring Exhibit.alg
universe u
variable {K : Type u} [Field K] {c d : K} {A A' L L' : AlgebraDG K}
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500



namespace Exhibit
variable (U : Exhibit c L)

abbrev source := U.period.folded U.label
abbrev target := U.special.fold

abbrev rr : Fold.Special U.source U.target :=
  Models.special U.cut (Roll.models U.mark U.along) U.special.models

def sequence : U.rr.Realizes (parameter c) :=
  Models.realization U.cut (Roll.models U.mark U.along) U.special.models U.time

abbrev v := U.special.models.labelUnit U.shift

/-- Data retained from the actual MF determination. The source
of rr is the folded integer cohomology after the given zigzag. -/
structure Pinned (U : Exhibit c L) : Prop where
  onto : Function.Surjective U.rr.f
  marks : ∀ i, U.rr.f (vertex (Weyl.diskArc c) i) = U.D.E i
  arrows : ∀ e, U.rr.f (standard (Weyl.diskArc c) e) = U.D.X e
  move : ∀ i, U.v.val * U.target.i (U.D.E i) =
    U.target.i (U.D.E (MOV.reflect i)) * U.v.val

/-- Exact reduction statement for a generator of the odd lattice.
The left side uses the original target of the dg comparison. -/
def Chosen (U : Exhibit c L) (w : U.period.Target) : Prop :=
  Nonempty (OddUnit U.source (second c) w) ∧
    U.rr.r w = U.target.i (U.D.E 1) * U.v.val ∧
    U.source.B = U.source.sandwiches w ∧
    Module.finrank K ((U.source.sandwiches w).map U.rr.r.toLinearMap) = 49

#print axioms rr
#print axioms sequence
#print axioms Pinned
#print axioms Chosen
end Exhibit

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk

