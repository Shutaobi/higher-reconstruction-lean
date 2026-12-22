import HigherReconstruction.DiagonalWalkNativeOrdinaryLowenTensorPullH31
import HigherReconstruction.DiagonalWalkActualTensorPullBij31

/-! After normalization, a published bijectivity claim about the
literal ordinary cochain restriction implies the corresponding
claim about that same native map, via the actual parity equivalence.
No graph-leg hypothesis or density theorem is proved by declaration. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalTower DiagonalClasses
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}
variable {r : ℤ}
set_option maxHeartbeats 1530000
set_option synthInstance.maxHeartbeats 157000

def nativeOrdinaryLowenTensorChainBack31 (L : Table.{u,max u v,w} k S) :
    Chain (nativeOrdinaryLowenTensorCochain31 L) (nativeHochActualTensorCochain31 L) where
  app r := (nativeHochTensorArityGauge31 L r).toLinearMap
  comm r f := by
    change (nativeHochActualTensorCochain31 L).d r (nativeHochTensorArityGauge31 L r f) =
      nativeHochTensorArityGauge31 L (r+1) (nativeHochTensorArityGauge31 L (r+1)
        ((nativeHochActualTensorCochain31 L).d r (nativeHochTensorArityGauge31 L r f)))
    rw [nativeHochTensorArityGauge_involutive31]

theorem nativeOrdinaryLowenTensorChain_quasi31 (L : Table.{u,max u v,w} k S) :
    Quasi (nativeOrdinaryLowenTensorChain31 L) := by
  constructor
  · intro i y hy
    let a := (nativeOrdinaryLowenTensorChainBack31 L).app (i+1) y
    have ha : (nativeHochActualTensorCochain31 L).d (i+1) a=0 := by
      change (nativeHochActualTensorCochain31 L).d (i+1) ((nativeOrdinaryLowenTensorChainBack31 L).app (i+1) y)=0
      rw [(nativeOrdinaryLowenTensorChainBack31 L).comm,hy,map_zero]
    refine ⟨a,ha,0,?_⟩
    rw [map_zero,add_zero]
    exact nativeHochTensorArityGauge_involutive31 y
  · intro i x _ hx
    obtain ⟨y,hy⟩ := hx
    refine ⟨(nativeOrdinaryLowenTensorChainBack31 L).app i y,?_⟩
    rw [(nativeOrdinaryLowenTensorChainBack31 L).comm,hy]
    exact nativeHochTensorArityGauge_involutive31 x

def nativeOrdinaryLowenTensorParityH31 (L : Table.{u,max u v,w} k S) (r : ℤ) :
    H (nativeHochActualTensorCochain31 L) r ≃ₗ[k] H (nativeOrdinaryLowenTensorCochain31 L) r :=
  LinearEquiv.ofBijective (onH (nativeOrdinaryLowenTensorChain31 L) r)
    (onH_bij _ (nativeOrdinaryLowenTensorChain_quasi31 L) r)

theorem nativeOrdinaryLowenTensorParityH_natural31 (q : Total F)
    (a : H (nativeHochActualTensorCochain31 M) r) :
    nativeOrdinaryLowenTensorParityH31 L r (nativeHochActualTensorPullH31 q r a) =
      nativeOrdinaryLowenTensorPullH31 q r (nativeOrdinaryLowenTensorParityH31 M r a) := by
  obtain ⟨c,rfl⟩ := (exacts (nativeHochActualTensorCochain31 M) r).mkQ_surjective a
  change onH (nativeOrdinaryLowenTensorChain31 L) r
    (nativeHochActualTensorPullH31 q r (cls (nativeHochActualTensorCochain31 M) r c)) =
      nativeOrdinaryLowenTensorPullH31 q r
        (onH (nativeOrdinaryLowenTensorChain31 M) r (cls (nativeHochActualTensorCochain31 M) r c))
  rw [nativeHochActualTensorPullH_cls31,onH_cls,onH_cls,nativeOrdinaryLowenTensorPullH_cls31]
  apply congrArg (cls (nativeOrdinaryLowenTensorCochain31 L) r)
  apply Subtype.ext
  exact nativeHochTensorArityGauge_restrict31 q c.val

theorem actualWalkPullH_bij_of_ordinaryLowenTensor31 (q : Total F) (r : ℤ)
    (h : Function.Bijective (nativeOrdinaryLowenTensorPullH31 q r)) :
    Function.Bijective (actualWalkPullH31 q r) := by
  apply actualWalkPullH_bij_of_actualTensor31 q r
  let E := nativeOrdinaryLowenTensorParityH31 L r
  let I := nativeOrdinaryLowenTensorParityH31 M r
  have hn (a : H (nativeHochActualTensorCochain31 M) r) :
      E (nativeHochActualTensorPullH31 q r a) = nativeOrdinaryLowenTensorPullH31 q r (I a) :=
    nativeOrdinaryLowenTensorParityH_natural31 q a
  constructor
  · intro x y e
    apply I.injective
    apply h.injective
    exact (hn x).symm.trans ((congrArg E e).trans (hn y))
  · intro y
    obtain ⟨z,hz⟩ := h.surjective (E y)
    obtain ⟨x,hx⟩ := I.surjective z
    refine ⟨x,E.injective ?_⟩
    exact (hn x).trans ((congrArg (nativeOrdinaryLowenTensorPullH31 q r) hx).trans hz)

#print axioms nativeOrdinaryLowenTensorChain_quasi31
#print axioms nativeOrdinaryLowenTensorParityH31
#print axioms nativeOrdinaryLowenTensorParityH_natural31
#print axioms actualWalkPullH_bij_of_ordinaryLowenTensor31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
