import HigherReconstruction.DiagonalBRTVNativeTestOutgoingChosenH31

/-! Under the *actual* outgoing identification, projection is
precomposition by the original i and lower inclusion is
precomposition by the same original connecting H¹ class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (H cycles cls exacts onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoingHRead_proj31 (hc : c.represents) (p : ℤ)
    (z : L.Hom Z W (p+1)) :
    actualNativeOutgoingHProj31 (Table.pre W c.f) p
      (actualNativeTestOutgoingHRead31 c W hc p z) =
        onH (Table.pre W c.i) (p+1) z := by
  obtain ⟨a,rfl⟩ := (exacts (L.hom Z W) (p+1)).mkQ_surjective z
  change actualNativeOutgoingHProj31 (Table.pre W c.f) p
      (actualNativeTestOutgoingHRead31 c W hc p (cls (L.hom Z W) (p+1) a)) =
        onH (Table.pre W c.i) (p+1) (cls (L.hom Z W) (p+1) a)
  rw [actualNativeTestOutgoingHRead_cls31,actualNativeOutgoingHProj_cls31,onH_cls]
  exact congrArg (cls (L.hom Y W) (p+1)) (Subtype.ext rfl)

theorem actualNativeTestOutgoingHRead_delta31 (hc : c.represents) (p : ℤ)
    (b : L.Hom X W p) :
    actualNativeTestOutgoingHRead31 c W hc p
      (L.comp (show p+(0+1)=p+1 by omega) b (actualNativeTestConnectingClass31 c hc)) =
        onH (actualNativeOutgoingInclude31 (Table.pre W c.f)) p b := by
  obtain ⟨z,rfl⟩ := (exacts (L.hom X W) p).mkQ_surjective b
  let a := DiagonalClasses.onCycles (actualNativeOutgoingInclude31 (Table.pre W c.f)) p z
  let w := actualNativeTestOutgoing_evalChosenCycle31 c W hc p a
  have hw : cls (L.hom Z W) (p+1) w = L.comp (show p+(0+1)=p+1 by omega)
      (cls (L.hom X W) p z) (actualNativeTestConnectingClass31 c hc) := by
    unfold actualNativeTestConnectingClass31
    rw [Table.comp_cls]
    apply congrArg (cls (L.hom Z W) (p+1))
    apply Subtype.ext
    let x := actualNativeTest_chooseIdConeLift31 c hc
    change L.m (add_zero (p+1)) (0 : (L.hom Y W).X (p+1)) x.x.val.1 +
      L.m (show p+(0+1)=p+1 by omega) z.val x.x.val.2 =
        L.m (show p+(0+1)=p+1 by omega) z.val x.x.val.2
    rw [map_zero,LinearMap.zero_apply,zero_add]
  calc
    _ = actualNativeTestOutgoingHRead31 c W hc p (cls (L.hom Z W) (p+1) w) :=
      congrArg (actualNativeTestOutgoingHRead31 c W hc p) hw.symm
    _ = onH (actualNativeTestOutgoingCheck31 c W) p
        (cls (actualNativeStepGradeCochain31 (L.hom Z W)) p w) :=
      (actualNativeTestOutgoingHRead_cls31 c W hc p w).trans
        (onH_cls (actualNativeTestOutgoingCheck31 c W) w).symm
    _ = cls (actualNativeOutgoingPair31 (Table.pre W c.f)) p a :=
      actualNativeTestOutgoing_checkEvalChosen31 c W hc p a
    _ = _ := (onH_cls (actualNativeOutgoingInclude31 (Table.pre W c.f)) z).symm

#print axioms actualNativeTestOutgoingHRead_proj31
#print axioms actualNativeTestOutgoingHRead_delta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
