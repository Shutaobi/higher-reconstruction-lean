import HigherReconstruction.DiagonalBRTVNativeKoszulFoldSingleParity31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31

/-! For the actual literal two-term Koszul input, the genuine native
Fold direct sum has one summand in each parity, not an auxiliary
carrier. Both conjugations read the very same literal closed arrow. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian PointRecovery.Morita KoszulBounded31
open SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4800

theorem literalFoldEvenOutside31 (Q : Z2.Label F) (i : ℤ) (hn : i≠0) (hp : i%2=0%2) :
    Subsingleton ((literalKoszulObj31 Q).base.cochain.X i) :=
  ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁
    i (by omega) hn

theorem literalFoldOddOutside31 (Q : Z2.Label F) (i : ℤ) (hn : i≠(-1)) (hp : i%2=1%2) :
    Subsingleton ((literalKoszulObj31 Q).base.cochain.X i) :=
  ordinaryStalkCone31_outside (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q) Q.down.d₁
    i hn (by omega)

def literalFoldEven31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 0 ≃ₗ[P k I] Q.down.size.part (P k I) 0 :=
  (foldSingleIso31 (literalKoszulObj31 Q) 0 0 rfl (literalFoldEvenOutside31 Q)).trans (literalKoszulZero31 Q)

def literalFoldOdd31 (Q : Z2.Label F) :
    foldParityRange31 (literalKoszulObj31 Q) 1 ≃ₗ[P k I] Q.down.size.part (P k I) (-1) :=
  (foldSingleIso31 (literalKoszulObj31 Q) (-1) 1 (by decide) (literalFoldOddOutside31 Q)).trans
    (literalKoszulMinusOne31 Q)

theorem literalFoldEven_recover31 (Q : Z2.Label F) (z : foldParityRange31 (literalKoszulObj31 Q) 0) :
    foldTotalIn31 (literalKoszulObj31 Q) 0 (foldSingle31 (literalKoszulObj31 Q) 0 z.val) = z.val :=
  (LinearMap.congr_fun (foldSingle_recoverParity31 (literalKoszulObj31 Q) 0 0 rfl
    (literalFoldEvenOutside31 Q)) z.val).trans (foldParityRange_fixed31 (literalKoszulObj31 Q) 0 z)

theorem literalFoldOdd_recover31 (Q : Z2.Label F) (z : foldParityRange31 (literalKoszulObj31 Q) 1) :
    foldTotalIn31 (literalKoszulObj31 Q) (-1) (foldSingle31 (literalKoszulObj31 Q) (-1) z.val) = z.val :=
  (LinearMap.congr_fun (foldSingle_recoverParity31 (literalKoszulObj31 Q) (-1) 1 (by decide)
    (literalFoldOddOutside31 Q)) z.val).trans (foldParityRange_fixed31 (literalKoszulObj31 Q) 1 z)

variable {Q T : Z2.Label F}
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)

theorem literalFoldEven_map31 (z : foldParityRange31 (literalKoszulObj31 Q) 0) :
    literalFoldEven31 T (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 (literalFoldEven31 Q z) := by
  let g := literalKoszulStrictHom31 x
  let w := foldSingle31 (literalKoszulObj31 Q) 0 z.val
  change literalKoszulZero31 T (foldSingle31 (literalKoszulObj31 T) 0
    (foldTotalMap31 g z.val)) = Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 (literalKoszulZero31 Q w)
  calc
    _ = literalKoszulZero31 T (foldSingle31 (literalKoszulObj31 T) 0
        (foldTotalMap31 g (foldTotalIn31 (literalKoszulObj31 Q) 0 w))) :=
      congrArg (fun v => literalKoszulZero31 T (foldSingle31 (literalKoszulObj31 T) 0 (foldTotalMap31 g v)))
        (literalFoldEven_recover31 Q z).symm
    _ = _ := by
      rw [foldTotalMap_on31,foldSingle_id31]
      exact literalKoszulMap_even_read31 x w

theorem literalFoldOdd_map31 (z : foldParityRange31 (literalKoszulObj31 Q) 1) :
    literalFoldOdd31 T (foldParityRangeMap31 (literalKoszulStrictHom31 x) 1 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) (literalFoldOdd31 Q z) := by
  let g := literalKoszulStrictHom31 x
  let w := foldSingle31 (literalKoszulObj31 Q) (-1) z.val
  change literalKoszulMinusOne31 T (foldSingle31 (literalKoszulObj31 T) (-1)
    (foldTotalMap31 g z.val)) = Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) (literalKoszulMinusOne31 Q w)
  calc
    _ = literalKoszulMinusOne31 T (foldSingle31 (literalKoszulObj31 T) (-1)
        (foldTotalMap31 g (foldTotalIn31 (literalKoszulObj31 Q) (-1) w))) :=
      congrArg (fun v => literalKoszulMinusOne31 T (foldSingle31 (literalKoszulObj31 T) (-1) (foldTotalMap31 g v)))
        (literalFoldOdd_recover31 Q z).symm
    _ = _ := by
      rw [foldTotalMap_on31,foldSingle_id31]
      exact literalKoszulMap_odd_read31 x w

#print axioms literalFoldEven31
#print axioms literalFoldOdd31
#print axioms literalFoldEven_map31
#print axioms literalFoldOdd_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
