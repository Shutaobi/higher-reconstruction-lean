import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31
import HigherReconstruction.DiagonalBRTVTestContractibleConeInvert31

/-! Abstract part of the actual denominator inversion: a strict
split cone with one killed label gives an inverse to its same
ingress class, directly from the chosen quotient epsilon. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onH onH_cls)
universe u v w t
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {Acy : S → Prop} {X Y Z : S}

theorem ExactDrinfeldFreeModel31.ingressClassInvertibleOfSplit31
    (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)
    (c : L.Test X Y Z) (d : SplitConeMatrix31 c) (hZ : Acy Z) :
    Q.dg.Invertible (onH (Q.ingress.map X Y) 0 (degreeZero c.f)) := by
  let t := Q.ingress.pushTest c
  have ht : t.represents := (Q.ingress.pushSplit d).represents
  have h := t.invertible_of_contraction31 ht (Q.epsilon Z hZ) (Q.d_epsilon Z hZ)
  rw [degreeZero,onH_cls]
  exact h

#print axioms ExactDrinfeldFreeModel31.ingressClassInvertibleOfSplit31
end HigherReconstruction.PointRecovery.Morita.Table
end
