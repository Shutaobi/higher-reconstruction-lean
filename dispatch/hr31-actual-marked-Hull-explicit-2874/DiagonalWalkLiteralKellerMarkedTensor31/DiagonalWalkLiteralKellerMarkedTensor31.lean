import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorParityH31
import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorUnit31

/-! The named split-generation theorem is stated for the literal
ordinary tensor H-map on the same table, with explicit fullness
and actual generation. The internal comparison preserves the very
same map and its marked class. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
set_option maxHeartbeats 1420000
set_option synthInstance.maxHeartbeats 154000

/-- Keller §4.6(b),(c) for this particular actual strictly full
restriction of the standard suspended ordinary Hochschild complex. -/
def LiteralKellerOrdinarySplitGeneration31 (k : Type u) [Field k] : Prop :=
  ∀ {C : Category.{u,max u v,(max u v)+1} k} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding C.dg) (q : Total F),
    (∀ X : C.Obj, C.dg.Hull (F.obj ()) X) →
    ∀ r : ℤ, Function.Bijective (nativeOrdinaryLowenTensorPullH31 q r)

theorem LiteralKellerOrdinarySplitGeneration31.toActual
    (law : LiteralKellerOrdinarySplitGeneration31.{u,v} k)
    {C : Category.{u,max u v,(max u v)+1} k} {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding C.dg) (q : Total F)
    (gen : ∀ X : C.Obj, C.dg.Hull (F.obj ()) X) (r : ℤ) :
    Function.Bijective (actualWalkPullH31 q r) :=
  actualWalkPullH_bij_of_ordinaryLowenTensor31 q r (law F q gen r)

theorem nativeOrdinaryLowenTensorUnit_pull_H31 (q : Total F) :
    nativeOrdinaryLowenTensorPullH31 q 0
      (onH (nativeOrdinaryLowenTensorChain31 M) 0 (nativeHochActualTensorUnit31 M)) =
        onH (nativeOrdinaryLowenTensorChain31 L) 0 (nativeHochActualTensorUnit31 L) := by
  rw [nativeOrdinaryLowenTensorUnit_H31 M,nativeOrdinaryLowenTensorUnit_H31 L,
    nativeOrdinaryLowenTensorPullH_cls31]
  apply congrArg (cls (nativeOrdinaryLowenTensorCochain31 L) 0)
  apply Subtype.ext
  exact nativeOrdinaryLowenTensorUnit_pull_val31 q

#print axioms LiteralKellerOrdinarySplitGeneration31.toActual
#print axioms nativeOrdinaryLowenTensorUnit_pull_H31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
