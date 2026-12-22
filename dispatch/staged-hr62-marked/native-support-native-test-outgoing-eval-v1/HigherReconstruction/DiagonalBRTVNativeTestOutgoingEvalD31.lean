import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEval31

/-! Signed differential of actual evaluation on an arbitrary
outgoing pair and incoming cone cochain. This gives a comparison
of complexes, not just a formula for closed data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoingEval_d31 {p q n : ℤ} (e : p+1+q=n)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p)
    (y : (mappingCone (Table.post U c.f)).X q) :
    (L.hom U W).d n (actualNativeTestOutgoingEval31 c W e a y) =
      actualNativeTestOutgoingEval31 c W (show p+1+1+q=n+1 by omega)
        ((actualNativeOutgoingPair31 (Table.pre W c.f)).d p a) y +
        twist (p+1) (actualNativeTestOutgoingEval31 c W (show p+1+(q+1)=n+1 by omega)
          a ((mappingCone (Table.post U c.f)).d q y)) := by
  have e₀ : p+(q+1)=n := by omega
  have e₁ : p+1+1+q=n+1 := by omega
  have e₂ : p+1+(q+1)=n+1 := by omega
  have e₃ : p+(q+1+1)=n+1 := by omega
  rw [actualNativeOutgoingPair_d31]
  change (L.hom U W).d n (L.m e a.1 y.1+L.m e₀ a.2 y.2) =
    L.m e₁ ((L.hom Y W).d (p+1) a.1) y.1 +
    L.m e₂ ((L.hom X W).d p a.2 - twist (p+1) (L.m (add_zero (p+1)) a.1 c.f.val)) y.2 +
      twist (p+1) (L.m e₂ a.1 ((L.hom U Y).d q y.1+L.m (zero_add (q+1)) c.f.val y.2) +
        L.m e₃ a.2 (-(L.hom U X).d (q+1) y.2))
  have ha := L.reassoc (add_zero (p+1)) e₂ (zero_add (q+1)) e₂ a.1 c.f.val y.2
  rw [map_add,L.leibniz e,L.leibniz e₀,map_add,map_neg,← ha]
  by_cases h : (p+1)%2=0
  · have h' : p%2≠0 := by omega
    simp only [twist,h,h',if_true,if_false,map_sub,LinearMap.sub_apply]
    abel
  · have h' : p%2=0 := by omega
    simp only [twist,h,h',if_true,if_false,map_sub,LinearMap.sub_apply,map_neg,LinearMap.neg_apply]
    abel

#print axioms actualNativeTestOutgoingEval_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
