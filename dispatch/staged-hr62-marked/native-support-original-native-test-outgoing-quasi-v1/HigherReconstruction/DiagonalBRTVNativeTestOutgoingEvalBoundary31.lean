import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalD31
import HigherReconstruction.DiagonalBRTVNativeClosedLeftDTransport31

/-! Boundary evaluation with the other variable closed. The
original shifted parity in the right-primitive rule is explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoingEval_leftD31 {p q n : ℤ} (e : p+1+q=n)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p)
    (y : cycles (mappingCone (Table.post U c.f)) q) :
    (L.hom U W).d n (actualNativeTestOutgoingEval31 c W e a y.val) =
      actualNativeTestOutgoingEval31 c W (show p+1+1+q=n+1 by omega)
        ((actualNativeOutgoingPair31 (Table.pre W c.f)).d p a) y.val := by
  rw [actualNativeTestOutgoingEval_d31,
    show (mappingCone (Table.post U c.f)).d q y.val = 0 from y.property,map_zero]
  simp [twist]

theorem actualNativeTestOutgoingEval_rightD31 {p q n : ℤ} (e : p+1+q=n)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) p)
    (y : (mappingCone (Table.post U c.f)).X q) :
    (L.hom U W).d n (actualNativeTestOutgoingEval31 c W e a.val y) =
      twist (p+1) (actualNativeTestOutgoingEval31 c W (show p+1+(q+1)=n+1 by omega)
        a.val ((mappingCone (Table.post U c.f)).d q y)) := by
  rw [actualNativeTestOutgoingEval_d31,
    show (actualNativeOutgoingPair31 (Table.pre W c.f)).d p a.val=0 from a.property,
    map_zero,LinearMap.zero_apply,zero_add]

theorem actualNativeTestOutgoingEval_rightBoundary31 {p q n : ℤ} (e : p+1+q=n)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) p)
    (y : (mappingCone (Table.post U c.f)).X q) :
    (L.hom U W).d n (twist (p+1) (actualNativeTestOutgoingEval31 c W e a.val y)) =
      actualNativeTestOutgoingEval31 c W (show p+1+(q+1)=n+1 by omega)
        a.val ((mappingCone (Table.post U c.f)).d q y) := by
  have h := actualNativeTestOutgoingEval_rightD31 c W e a y
  by_cases s : (p+1)%2=0
  · simpa [twist,s] using h
  · simp only [twist,s,if_false,map_neg]
    rw [h]
    simp [twist,s]

theorem actualNativeTestOutgoingEval_closed31 {p q n : ℤ} (e : p+1+q=n)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) p)
    (y : cycles (mappingCone (Table.post U c.f)) q) :
    (L.hom U W).d n (actualNativeTestOutgoingEval31 c W e a.val y.val) = 0 := by
  rw [actualNativeTestOutgoingEval_rightD31 c W e a y.val,
      show (mappingCone (Table.post U c.f)).d q y.val = 0 from y.property,map_zero]
  simp [twist]

theorem actualNativeClosedLeftDTransportAt31 {A B C : S} {p q i t n : ℤ}
    (e₀ : p+q=i) (e : q+1=t) (g : p+t=n) (g' : i+1=n)
    (x : L.ZMap B C p) (z : (L.hom A B).X q) :
    L.m g x.val (cast (congrArg (L.hom A B).X e) ((L.hom A B).d q z)) =
      cast (congrArg (L.hom A C).X g') ((L.hom A C).d i (twist p (L.m e₀ x.val z))) := by
  cases e₀
  exact actualNativeClosedLeftDTransport31 e g g' x z

#print axioms actualNativeTestOutgoingEval_leftD31
#print axioms actualNativeTestOutgoingEval_rightD31
#print axioms actualNativeTestOutgoingEval_rightBoundary31
#print axioms actualNativeTestOutgoingEval_closed31
#print axioms actualNativeClosedLeftDTransportAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
