import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorParityH31
import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorGraph31

/-! The specific published Keller graph statements are separated
from the internal normalization of the genuinely same restrictions.
Keller, Derived invariance of higher structures, §§4.3–4.6:
the graph seam is B(b,F a), the inclusions are the literal left
and right legs, and the left conclusion uses quasi-equivalence.
We do not replace either map by an arbitrary HH isomorphism. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {C D : Category.{u,max u v,w} k}
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 150000

/-- Keller §4.6, right leg. The original embedding supplies
quasi-fully-faithfulness. Its two object universes may differ. -/
def LiteralKellerOrdinaryGraphRight31 (F : L.Embedding M) : Prop :=
  ∀ r : ℤ, Function.Bijective (nativeOrdinaryLowenTensorPullH31 (right_total F) r)

/-- Keller §4.6(b), left leg, on the graph of the original
quasi-equivalence (not on an arbitrary quasi-fully-faithful functor). -/
def LiteralKellerOrdinaryGraphLeft31 (F : QuasiEquivalence C D) : Prop :=
  ∀ r : ℤ, Function.Bijective (nativeOrdinaryLowenTensorPullH31 (left_total F.toEmbedding) r)

theorem LiteralKellerOrdinaryGraphRight31.toActual {F : L.Embedding M}
    (h : LiteralKellerOrdinaryGraphRight31 F) (r : ℤ) :
    Function.Bijective (actualWalkPullH31 (right_total F) r) :=
  actualWalkPullH_bij_of_ordinaryLowenTensor31 (right_total F) r (h r)

theorem LiteralKellerOrdinaryGraphLeft31.toActual {F : QuasiEquivalence C D}
    (h : LiteralKellerOrdinaryGraphLeft31 F) (r : ℤ) :
    Function.Bijective (actualWalkPullH31 (left_total F.toEmbedding) r) :=
  actualWalkPullH_bij_of_ordinaryLowenTensor31 (left_total F.toEmbedding) r (h r)

#print axioms LiteralKellerOrdinaryGraphRight31.toActual
#print axioms LiteralKellerOrdinaryGraphLeft31.toActual
end HigherReconstruction.PointRecovery.Morita.Hoch
end
