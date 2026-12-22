import HigherReconstruction.DiagonalBRTVActualLiteralFoldSingleParity31

/-! Read both d+h blocks of the genuine native Fold of the actual
literal two-term Koszul model on the original factorization. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4800

theorem literalFoldEven_d₁31 (Q : Z2.Label F)
    (z : foldParityRange31 (literalKoszulObj31 Q) 1) :
    literalFoldEven31 Q (foldParityRangeD31 (literalKoszulObj31 Q) 1 0 (by decide) z) =
      Q.down.d₁ (literalFoldOdd31 Q z) := by
  let X := literalKoszulObj31 Q
  let w := foldSingle31 X (-1) z.val
  change literalKoszulZero31 Q (foldSingle31 X 0 (foldTotalCurved31 X z.val)) =
    Q.down.d₁ (literalKoszulMinusOne31 Q w)
  calc
    _ = literalKoszulZero31 Q (foldSingle31 X 0 (foldTotalCurved31 X (foldTotalIn31 X (-1) w))) :=
      congrArg (fun v => literalKoszulZero31 Q (foldSingle31 X 0 (foldTotalCurved31 X v)))
        (literalFoldOdd_recover31 Q z).symm
    _ = _ := by
      rw [foldTotalCurved31,LinearMap.add_apply,foldTotalD_on31,foldTotalH_on31]
      change literalKoszulZero31 Q (foldSingle31 X 0
        (foldTotalIn31 X 0 ((literalKoszulComplex31 Q).cochain.d (-1) w) +
          foldTotalIn31 X (-2) (literalKoszulH31 Q (-1) w))) = _
      rw [literalKoszulH_other31 Q (-1) (by decide),map_zero,add_zero,foldSingle_id31]
      exact literalKoszul_d_read31 Q w

theorem literalFoldOdd_d₀31 (Q : Z2.Label F)
    (z : foldParityRange31 (literalKoszulObj31 Q) 0) :
    literalFoldOdd31 Q (foldParityRangeD31 (literalKoszulObj31 Q) 0 1 (by decide) z) =
      Q.down.d₀ (literalFoldEven31 Q z) := by
  let X := literalKoszulObj31 Q
  let w := foldSingle31 X 0 z.val
  change literalKoszulMinusOne31 Q (foldSingle31 X (-1) (foldTotalCurved31 X z.val)) =
    Q.down.d₀ (literalKoszulZero31 Q w)
  have hd : (literalKoszulComplex31 Q).cochain.d 0 w = 0 :=
    @Subsingleton.elim _ (ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q)
      (N:=literalKoszulEven31 Q) Q.down.d₁ 1 (by decide) (by decide)) _ _
  calc
    _ = literalKoszulMinusOne31 Q (foldSingle31 X (-1) (foldTotalCurved31 X (foldTotalIn31 X 0 w))) :=
      congrArg (fun v => literalKoszulMinusOne31 Q (foldSingle31 X (-1) (foldTotalCurved31 X v)))
        (literalFoldEven_recover31 Q z).symm
    _ = _ := by
      rw [foldTotalCurved31,LinearMap.add_apply,foldTotalD_on31,foldTotalH_on31]
      change literalKoszulMinusOne31 Q (foldSingle31 X (-1)
        (foldTotalIn31 X 1 ((literalKoszulComplex31 Q).cochain.d 0 w) +
          foldTotalIn31 X (-1) (literalKoszulH31 Q 0 w))) = _
      rw [hd,map_zero,zero_add,foldSingle_id31]
      rw [literalKoszulH_zero31 Q,LinearEquiv.apply_symm_apply]

#print axioms literalFoldEven_d₁31
#print axioms literalFoldOdd_d₀31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
