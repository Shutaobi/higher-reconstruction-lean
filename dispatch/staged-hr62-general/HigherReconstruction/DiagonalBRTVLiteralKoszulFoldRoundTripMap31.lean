import HigherReconstruction.DiagonalBRTVLiteralKoszulFoldRoundTrip31

/-! On the exact E_Q objects the native Fold reads original literal
arrows block for block, and these original two terms are projective. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
open KoszulBounded31
universe u
variable {k I : Type u} [Field k] {F : P k I} {Q T : Z2.Label F}
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalFoldMap_even31 (z : Q.down.size.part (P k I) 0) :
    literalFoldEven31 T
      (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0 ((literalFoldEven31 Q).symm z)) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 z := by
  let t := Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 z
  have ht : (literalKoszulZero31 T)
      (literalKoszulMap31 x 0 ((literalKoszulZero31 Q).symm z)) = t := by
    rw [literalKoszulMap_even_read31,LinearEquiv.apply_symm_apply]
  have hh : foldParityRangeMap31 (literalKoszulStrictHom31 x) 0 ((literalFoldEven31 Q).symm z) =
      (literalFoldEven31 T).symm t := by
    apply Subtype.ext
    change foldTotalMap31 (literalKoszulStrictHom31 x) ((literalFoldEven31 Q).symm z).val =
      ((literalFoldEven31 T).symm t).val
    rw [literalFoldEven_symm_val31,literalFoldEven_symm_val31,foldTotalMap_on31]
    exact congrArg (foldTotalIn31 (literalKoszulObj31 T) 0)
      ((literalKoszulZero31 T).injective (ht.trans ((literalKoszulZero31 T).apply_symm_apply t).symm))
  rw [hh,LinearEquiv.apply_symm_apply]

theorem literalFoldMap_odd31 (z : Q.down.size.part (P k I) (-1)) :
    literalFoldOdd31 T
      (foldParityRangeMap31 (literalKoszulStrictHom31 x) 1 ((literalFoldOdd31 Q).symm z)) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) z := by
  let t := Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) z
  have ht : (literalKoszulMinusOne31 T)
      (literalKoszulMap31 x (-1) ((literalKoszulMinusOne31 Q).symm z)) = t := by
    rw [literalKoszulMap_odd_read31,LinearEquiv.apply_symm_apply]
  have hh : foldParityRangeMap31 (literalKoszulStrictHom31 x) 1 ((literalFoldOdd31 Q).symm z) =
      (literalFoldOdd31 T).symm t := by
    apply Subtype.ext
    change foldTotalMap31 (literalKoszulStrictHom31 x) ((literalFoldOdd31 Q).symm z).val =
      ((literalFoldOdd31 T).symm t).val
    rw [literalFoldOdd_symm_val31,literalFoldOdd_symm_val31,foldTotalMap_on31]
    exact congrArg (foldTotalIn31 (literalKoszulObj31 T) (-1))
      ((literalKoszulMinusOne31 T).injective (ht.trans ((literalKoszulMinusOne31 T).apply_symm_apply t).symm))
  rw [hh,LinearEquiv.apply_symm_apply]

theorem literalKoszulTermProjective31 (Q : Z2.Label F) (i : ℤ) :
    Module.Projective (P k I) ((literalKoszulObj31 Q).base.cochain.X i) := by
  by_cases h0 : i=0
  · subst i
    letI := Q.down.free 0
    let e := literalKoszulZero31 Q
    exact Module.Projective.of_split e.toLinearMap e.symm.toLinearMap
      (LinearMap.ext e.symm_apply_apply)
  · by_cases hm : i=(-1)
    · subst i
      letI := Q.down.free (-1)
      let e := literalKoszulMinusOne31 Q
      exact Module.Projective.of_split e.toLinearMap e.symm.toLinearMap
        (LinearMap.ext e.symm_apply_apply)
    · letI := literalKoszulOutside31 Q i hm h0
      exact Module.Projective.of_split
        (0 : (literalKoszulObj31 Q).base.cochain.X i →ₗ[P k I] P k I)
        (0 : P k I →ₗ[P k I] (literalKoszulObj31 Q).base.cochain.X i)
        (LinearMap.ext fun _ => Subsingleton.elim _ _)

#print axioms literalFoldMap_even31
#print axioms literalFoldMap_odd31
#print axioms literalKoszulTermProjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
