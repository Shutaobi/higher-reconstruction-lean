import HigherReconstruction.DiagonalBRTVNativeKoszulFoldSingleParity31
import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31

/-! The actual strict two-term K-model of a literal factorization folds
back to the same two modules and the same d₀,d₁, without framing changes. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
open SYStalk.StalkBounded KoszulBounded31
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : Z2.Label F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

theorem literalKoszulOutside31 (i : ℤ) (hm : i≠ -1) (h0 : i≠0) :
    Subsingleton ((literalKoszulObj31 Q).base.cochain.X i) :=
  ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁ i hm h0

def literalFoldEven31 :
    foldParityRange31 (literalKoszulObj31 Q) 0 ≃ₗ[P k I] Q.down.size.part (P k I) 0 :=
  (foldSingleIso31 (literalKoszulObj31 Q) 0 0 rfl
    (fun i hi hp => literalKoszulOutside31 Q i (by omega) hi)).trans (literalKoszulZero31 Q)

def literalFoldOdd31 :
    foldParityRange31 (literalKoszulObj31 Q) 1 ≃ₗ[P k I] Q.down.size.part (P k I) (-1) :=
  (foldSingleIso31 (literalKoszulObj31 Q) (-1) 1 (by decide)
    (fun i hi hp => literalKoszulOutside31 Q i hi (by omega))).trans (literalKoszulMinusOne31 Q)

theorem literalFoldEven_symm_val31 (z : Q.down.size.part (P k I) 0) :
    ((literalFoldEven31 Q).symm z).val =
      foldTotalIn31 (literalKoszulObj31 Q) 0 ((literalKoszulZero31 Q).symm z) := rfl

theorem literalFoldOdd_symm_val31 (z : Q.down.size.part (P k I) (-1)) :
    ((literalFoldOdd31 Q).symm z).val =
      foldTotalIn31 (literalKoszulObj31 Q) (-1) ((literalKoszulMinusOne31 Q).symm z) := rfl

theorem literalFoldD_even31 (z : Q.down.size.part (P k I) 0) :
    literalFoldOdd31 Q (foldParityRangeD31 (literalKoszulObj31 Q) 0 1 (by decide)
      ((literalFoldEven31 Q).symm z)) = Q.down.d₀ z := by
  have h : foldParityRangeD31 (literalKoszulObj31 Q) 0 1 (by decide)
      ((literalFoldEven31 Q).symm z) = (literalFoldOdd31 Q).symm (Q.down.d₀ z) := by
    apply Subtype.ext
    change foldTotalCurved31 (literalKoszulObj31 Q) ((literalFoldEven31 Q).symm z).val =
      ((literalFoldOdd31 Q).symm (Q.down.d₀ z)).val
    rw [literalFoldEven_symm_val31,literalFoldOdd_symm_val31]
    change foldTotalD31 (literalKoszulObj31 Q) _ + foldTotalH31 (literalKoszulObj31 Q) _ = _
    rw [foldTotalD_on31,foldTotalH_on31]
    letI := literalKoszulOutside31 Q 1 (by decide) (by decide)
    have hd : (literalKoszulComplex31 Q).cochain.d 0 ((literalKoszulZero31 Q).symm z) = 0 :=
      Subsingleton.elim _ _
    change foldTotalIn31 (literalKoszulObj31 Q) 1
      ((literalKoszulComplex31 Q).cochain.d 0 ((literalKoszulZero31 Q).symm z)) +
      foldTotalIn31 (literalKoszulObj31 Q) (-1) (literalKoszulH31 Q 0 ((literalKoszulZero31 Q).symm z)) = _
    rw [hd,map_zero,zero_add,literalKoszulH_zero31,LinearEquiv.apply_symm_apply]
  rw [h,LinearEquiv.apply_symm_apply]

theorem literalFoldD_odd31 (z : Q.down.size.part (P k I) (-1)) :
    literalFoldEven31 Q (foldParityRangeD31 (literalKoszulObj31 Q) 1 0 (by decide)
      ((literalFoldOdd31 Q).symm z)) = Q.down.d₁ z := by
  have h : foldParityRangeD31 (literalKoszulObj31 Q) 1 0 (by decide)
      ((literalFoldOdd31 Q).symm z) = (literalFoldEven31 Q).symm (Q.down.d₁ z) := by
    apply Subtype.ext
    change foldTotalCurved31 (literalKoszulObj31 Q) ((literalFoldOdd31 Q).symm z).val =
      ((literalFoldEven31 Q).symm (Q.down.d₁ z)).val
    rw [literalFoldEven_symm_val31,literalFoldOdd_symm_val31]
    change foldTotalD31 (literalKoszulObj31 Q) _ + foldTotalH31 (literalKoszulObj31 Q) _ = _
    rw [foldTotalD_on31,foldTotalH_on31]
    have hd : (literalKoszulComplex31 Q).cochain.d (-1) ((literalKoszulMinusOne31 Q).symm z) =
        (literalKoszulZero31 Q).symm (Q.down.d₁ z) :=
      (literalKoszulZero31 Q).injective ((literalKoszul_d_minusOne31 Q z).trans
        ((literalKoszulZero31 Q).apply_symm_apply _).symm)
    change foldTotalIn31 (literalKoszulObj31 Q) 0
      ((literalKoszulComplex31 Q).cochain.d (-1) ((literalKoszulMinusOne31 Q).symm z)) +
      foldTotalIn31 (literalKoszulObj31 Q) (-2) (literalKoszulH31 Q (-1) ((literalKoszulMinusOne31 Q).symm z)) = _
    rw [hd,literalKoszulH_other31 Q (-1) (by decide),map_zero,add_zero]
  rw [h,LinearEquiv.apply_symm_apply]

#print axioms literalFoldEven31
#print axioms literalFoldOdd31
#print axioms literalFoldD_even31
#print axioms literalFoldD_odd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
