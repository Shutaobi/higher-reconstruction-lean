import HigherReconstruction.DiagonalWalkActualTensorHRestrictCore31

/-! Transfer a bijectivity statement about the *literal actual tensor
restriction* to the original cochain model.  The two comparisons are
the canonical chain equivalences already constructed degree by degree;
no unrelated HH equivalence or dense conclusion is used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

theorem actualWalkPullH_bij_of_actualTensor31 (q : Total F) (r : ℤ)
    (h : Function.Bijective (onH (nativeHochActualTensorPull31 q) r)) :
    Function.Bijective (actualWalkPullH31 q r) := by
  let E := nativeHochActualTensorH31 L r
  let I := nativeHochActualTensorH31 M r
  have hn (a : H (actualWalkHochschild31 M) r) :
      E (actualWalkPullH31 q r a) = onH (nativeHochActualTensorPull31 q) r (I a) :=
    nativeHochActualTensorH_natural31 (r:=r) q a
  constructor
  · intro x y e
    apply I.injective
    apply h.injective
    exact (hn x).symm.trans ((congrArg E e).trans (hn y))
  · intro y
    obtain ⟨z,hz⟩ := h.surjective (E y)
    obtain ⟨x,hx⟩ := I.surjective z
    refine ⟨x,E.injective ?_⟩
    exact (hn x).trans ((congrArg (onH (nativeHochActualTensorPull31 q) r) hx).trans hz)

#print axioms actualWalkPullH_bij_of_actualTensor31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
