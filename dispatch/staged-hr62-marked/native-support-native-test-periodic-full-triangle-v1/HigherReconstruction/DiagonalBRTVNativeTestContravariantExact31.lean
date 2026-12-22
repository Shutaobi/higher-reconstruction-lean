import HigherReconstruction.DiagonalBRTVNativeTestOutgoingReads31
import HigherReconstruction.DiagonalBRTVNativeOutgoingExact31

/-! The three contravariant exactness laws of the same actual Test.
Each passes through its verified original outgoing pair and
original connecting class, not through a new abstract triangle. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTest_contravariantFirstExact31 (hc : c.represents) (p : ℤ)
    (b : L.Hom X W p) :
    L.comp (show p+(0+1)=p+1 by omega) b (actualNativeTestConnectingClass31 c hc)=0 ↔
      ∃ a : L.Hom Y W p, onH (Table.pre W c.f) p a=b := by
  rw [← actualNativeOutgoingLowerExact31 (Table.pre W c.f) p b]
  constructor
  · intro h
    rw [← actualNativeTestOutgoingHRead_delta31 c W hc p b,h,map_zero]
  · intro h
    apply (actualNativeTestOutgoingHRead31 c W hc p).injective
    exact (actualNativeTestOutgoingHRead_delta31 c W hc p b).trans (h.trans (map_zero _).symm)

theorem actualNativeTest_contravariantMiddleExact31 (hc : c.represents) (p : ℤ)
    (z : L.Hom Z W (p+1)) :
    onH (Table.pre W c.i) (p+1) z=0 ↔
      ∃ b : L.Hom X W p, L.comp (show p+(0+1)=p+1 by omega) b (actualNativeTestConnectingClass31 c hc)=z := by
  rw [← actualNativeTestOutgoingHRead_proj31 c W hc p z,actualNativeOutgoingMiddleExact31]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(actualNativeTestOutgoingHRead31 c W hc p).injective
      ((actualNativeTestOutgoingHRead_delta31 c W hc p b).trans hb)⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(actualNativeTestOutgoingHRead_delta31 c W hc p b).symm.trans
      (congrArg (actualNativeTestOutgoingHRead31 c W hc p) hb)⟩

theorem actualNativeTest_contravariantTailExact31 (hc : c.represents) (p : ℤ)
    (a : L.Hom Y W (p+1)) :
    onH (Table.pre W c.f) (p+1) a=0 ↔
      ∃ z : L.Hom Z W (p+1), onH (Table.pre W c.i) (p+1) z=a := by
  rw [actualNativeOutgoingUpperExact31]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (actualNativeTestOutgoingHRead31 c W hc p).surjective x
    exact ⟨z,(actualNativeTestOutgoingHRead_proj31 c W hc p z).symm.trans hx⟩
  · rintro ⟨z,hz⟩
    exact ⟨actualNativeTestOutgoingHRead31 c W hc p z,
      (actualNativeTestOutgoingHRead_proj31 c W hc p z).trans hz⟩

#print axioms actualNativeTest_contravariantFirstExact31
#print axioms actualNativeTest_contravariantMiddleExact31
#print axioms actualNativeTest_contravariantTailExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
