import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalBoundary31
import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEvalResidual31
import HigherReconstruction.DiagonalBRTVNativeTestConePreChain31

/-! The exact outgoing correction from actual residual primitives on
the two original cone generators. The signs cancel precisely for
the lower row of the original shifted outgoing cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
open DiagonalClasses (cycles)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoing_liftCorrection31 (p : ℤ)
    (a : cycles (actualNativeOutgoingPair31 (Table.pre W c.f)) (p+1))
    (x : NativeTestIdConeLift31 c)
    (s : (mappingCone (Table.post Y c.f)).X (-1)) (t : (mappingCone (Table.post X c.f)).X (-2))
    (hs : (mappingCone (Table.post Y c.f)).d (-1) s = actualNativeTestResidualY31 c x)
    (ht : (mappingCone (Table.post X c.f)).d (-2) t +
      (actualNativeTestConePreChain31 c c.f).app (-1) s = actualNativeTestResidualX31 c x) :
    let y := actualNativeTestOutgoingEval31 c W (add_zero (p+1+1)) a.val x.x.val
    let s' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-1)=p+1 by omega) a.val s
    let t' := actualNativeTestOutgoingEval31 c W (show p+1+1+(-2)=p by omega) a.val t
    (actualNativeTestOutgoingCheck31 c W).app (p+1) y +
      (actualNativeOutgoingPair31 (Table.pre W c.f)).d p
        (twist (p+1+1) s',twist (p+1+1) t') = a.val := by
  let y := actualNativeTestOutgoingEval31 c W (add_zero (p+1+1)) a.val x.x.val
  let e₁ : p+1+1+(-1)=p+1 := by omega
  let e₂ : p+1+1+(-2)=p := by omega
  let s' := actualNativeTestOutgoingEval31 c W e₁ a.val s
  let t' := actualNativeTestOutgoingEval31 c W e₂ a.val t
  have h₁ : (L.hom Y W).d (p+1) (twist (p+1+1) s') =
      actualNativeTestOutgoingEval31 c W (add_zero (p+1+1)) a.val (actualNativeTestResidualY31 c x) :=
    (actualNativeTestOutgoingEval_rightBoundary31 c W e₁ a s).trans
      (congrArg (actualNativeTestOutgoingEval31 c W (add_zero (p+1+1)) a.val) hs)
  have h₂ : (L.hom X W).d p (twist (p+1+1) t') =
      actualNativeTestOutgoingEval31 c W e₁ a.val ((mappingCone (Table.post X c.f)).d (-2) t) :=
    actualNativeTestOutgoingEval_rightBoundary31 c W e₂ a t
  have h₃ : actualNativeTestOutgoingEval31 c W e₁ a.val (actualNativeTestResidualX31 c x) =
      actualNativeTestOutgoingEval31 c W e₁ a.val ((mappingCone (Table.post X c.f)).d (-2) t) +
        (Table.pre W c.f).app (p+1) s' := by
    calc
      _ = actualNativeTestOutgoingEval31 c W e₁ a.val
          ((mappingCone (Table.post X c.f)).d (-2) t + (actualNativeTestConePreChain31 c c.f).app (-1) s) :=
        congrArg (actualNativeTestOutgoingEval31 c W e₁ a.val) ht.symm
      _ = _ := by
        rw [map_add,actualNativeTestConePre_read31,
          actualNativeTestOutgoingEval_pre31 c W (add_zero (-1)) e₁ e₁ (add_zero (p+1))] ; rfl
  have sign : twist (p+1) ((Table.pre W c.f).app (p+1) (twist (p+1+1) s')) =
      -(Table.pre W c.f).app (p+1) s' := by
    by_cases h : (p+1)%2=0
    · have h' : (p+1+1)%2≠0 := by omega
      simp [twist,h,h']
    · have h' : (p+1+1)%2=0 := by omega
      simp [twist,h,h']
  change (actualNativeTestOutgoingCheck31 c W).app (p+1) y +
    (actualNativeOutgoingPair31 (Table.pre W c.f)).d p (twist (p+1+1) s',twist (p+1+1) t') = a.val
  rw [actualNativeOutgoingPair_d31]
  apply Prod.ext
  · change ((actualNativeTestOutgoingCheck31 c W).app (p+1) y).1 +
      (L.hom Y W).d (p+1) (twist (p+1+1) s') = a.val.1
    rw [h₁,actualNativeTestOutgoingEval_YResidual31]
    change ((actualNativeTestOutgoingCheck31 c W).app (p+1) y).1 +
      (a.val.1-((actualNativeTestOutgoingCheck31 c W).app (p+1) y).1) = a.val.1
    abel
  · change ((actualNativeTestOutgoingCheck31 c W).app (p+1) y).2 +
      ((L.hom X W).d p (twist (p+1+1) t') -
        twist (p+1) ((Table.pre W c.f).app (p+1) (twist (p+1+1) s'))) = a.val.2
    rw [h₂,sign,sub_neg_eq_add,← h₃,actualNativeTestOutgoingEval_XResidual31]
    change ((actualNativeTestOutgoingCheck31 c W).app (p+1) y).2 +
      (a.val.2-((actualNativeTestOutgoingCheck31 c W).app (p+1) y).2) = a.val.2
    abel

#print axioms actualNativeTestOutgoing_liftCorrection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
