import HigherReconstruction.D5GeoOppositeMoment
import HigherReconstruction.D5GeoChosenOrdinary

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment
open MulOpposite
universe u
section Central
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]

theorem central_choices (D : Diagram (0 : Weyl.Vec K) B) :
    D.opposite.E 3 = op (D.E 3) ∧
    D.opposite.spin.E 3 = op (D.E 4) := by
  exact ⟨rfl,rfl⟩
end Central
section Deformed
open Disk GenericDoubleRoot Singular
open Transfer Fibre.MF FiniteQuotient
open HigherReconstruction.HHPrimitive
variable {K : Type u} [Field K] [CharZero K] {c d : K}
attribute [local instance] Ordered.scalars Fibre.MF.scalars
attribute [local instance] MarkedData.addM MarkedData.baseM MarkedData.vecM MarkedData.scalars
  MarkedData.ambient MarkedData.compatible MarkedData.addA MarkedData.modA MarkedData.ring MarkedData.alg

theorem original_choices (T : MarkedData c) (U : MarkedData d) (base : Block.RootCondition K) :
    T.transport U base (T.s.vertex 3) = U.s.vertex 3 ∧
    T.transport U base (T.s.vertex 4) = U.s.vertex 4 ∧
    Diagram.flipCartan (Weyl.diskArc c) ≠ Weyl.diskArc d :=
  ⟨T.transport_vertex U base 3,T.transport_vertex U base 4,Diagram.flip_not_chosen_arc c d⟩
end Deformed
#print axioms central_choices
#print axioms original_choices
end HigherReconstruction.D5Contact.Formal.Geometry.Moment
