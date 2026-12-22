import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralStrictInverse31

/-! Both literal inverse witnesses are on the actual strict Fold
image of the same original chain map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

variable {A B : actualKoszulFiniteProjectiveObj31 F} {f : A.val ⟶ B.val}
variable (Q : ActualFoldNativeQuasiInverse31 f)

theorem actualCohsFoldLiteral_inverseLeft31 :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 B) (actualCohsFoldLabel31 B)).d (-1) (actualCohsFoldLiteralOdd31 B Q.b) =
      (Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 B) -
        (Z2.literal (algebraMap k (P k I)) F).dg.m (zero_add (0:ℤ))
          (actualCohsFoldLiteralStrictCycle31 f).val (actualCohsFoldLiteralInverseCycle31 Q).val := by
  classical
  apply Subtype.ext
  let φ := algebraMap k (P k I)
  let L := (Z2.literal φ F).dg
  let U := actualCohsFoldLabel31 A
  let V := actualCohsFoldLabel31 B
  let f' := actualCohsFoldLiteralStrictCycle31 f
  let g' := actualCohsFoldLiteralInverseCycle31 Q
  change Z2.raw φ ((L.hom V V).d (-1) (actualCohsFoldLiteralOdd31 B Q.b)) =
    Z2.raw φ (L.id V) - Z2.raw φ (L.m (zero_add (0 : ℤ)) f'.val g'.val)
  refine (actualCohsFoldLiteralOdd_diff31 B Q.b _ Q.left Q.b₀ Q.b₁).trans ?_
  have hf := actualCohsFoldLiteralStrictCycle_raw31 f
  have he := Z2.entry_mul (f:=F) (q:=V) (r':=U) (t:=V) φ (zero_add (0:ℤ)) f'.val g'.val
  rw [foldFramedEvenRaw_sub31]
  change foldFramedEvenRaw31 B.property B.property
      (LinearMap.id : Module.End (P k I) (foldTotalCarrier31 B.val)) -
    foldFramedEvenRaw31 B.property B.property ((foldTotalMap31 f).comp Q.v) = _
  rw [foldFramedEvenRaw_id31 B.property, foldFramedEvenRaw_comp31 B.property A.property B.property Q.v (foldTotalMap31 f) Q.v₀ Q.v₁,
    foldFramedEvenRaw_strict31]
  have hf' : Z2.raw φ f'.val =
      foldFramedRaw31 A.property B.property (ofChain (A:=A.val.base) (B:=B.val.base) f.val).val := hf
  have hg' : Z2.raw φ g'.val = foldFramedEvenRaw31 B.property A.property Q.v := rfl
  rw [hf',hg'] at he
  exact congrArg₂ (·-·) (Z2.entry_id φ V).symm he.symm

theorem actualCohsFoldLiteral_inverseRight31 :
    ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1) (actualCohsFoldLiteralOdd31 A Q.a) =
      (Z2.literal (algebraMap k (P k I)) F).dg.id (actualCohsFoldLabel31 A) -
        (Z2.literal (algebraMap k (P k I)) F).dg.m (zero_add (0:ℤ))
          (actualCohsFoldLiteralInverseCycle31 Q).val (actualCohsFoldLiteralStrictCycle31 f).val := by
  classical
  apply Subtype.ext
  let φ := algebraMap k (P k I)
  let L := (Z2.literal φ F).dg
  let U := actualCohsFoldLabel31 A
  let V := actualCohsFoldLabel31 B
  let f' := actualCohsFoldLiteralStrictCycle31 f
  let g' := actualCohsFoldLiteralInverseCycle31 Q
  change Z2.raw φ ((L.hom U U).d (-1) (actualCohsFoldLiteralOdd31 A Q.a)) =
    Z2.raw φ (L.id U) - Z2.raw φ (L.m (zero_add (0 : ℤ)) g'.val f'.val)
  refine (actualCohsFoldLiteralOdd_diff31 A Q.a _ Q.right Q.a₀ Q.a₁).trans ?_
  have hf := actualCohsFoldLiteralStrictCycle_raw31 f
  have he := Z2.entry_mul (f:=F) (q:=U) (r':=V) (t:=U) φ (zero_add (0:ℤ)) g'.val f'.val
  rw [foldFramedEvenRaw_sub31]
  change foldFramedEvenRaw31 A.property A.property
      (LinearMap.id : Module.End (P k I) (foldTotalCarrier31 A.val)) -
    foldFramedEvenRaw31 A.property A.property (Q.v.comp (foldTotalMap31 f)) = _
  rw [foldFramedEvenRaw_id31 A.property, foldFramedEvenRaw_comp31 A.property B.property A.property (foldTotalMap31 f) Q.v
      (foldParityProject_map31 f 0) (foldParityProject_map31 f 1),
    foldFramedEvenRaw_strict31]
  have hf' : Z2.raw φ f'.val =
      foldFramedRaw31 A.property B.property (ofChain (A:=A.val.base) (B:=B.val.base) f.val).val := hf
  have hg' : Z2.raw φ g'.val = foldFramedEvenRaw31 B.property A.property Q.v := rfl
  rw [hg',hf'] at he
  exact congrArg₂ (·-·) (Z2.entry_id φ U).symm he.symm

#print axioms actualCohsFoldLiteral_inverseLeft31
#print axioms actualCohsFoldLiteral_inverseRight31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
