import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftCochain31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativePositiveExact31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeGoodShiftLowMaps31

/-! Exactness of the actual adjacent rows at strictly positive middle
degree of the good shift, using the exact bottom range lemma at the
first such row and the actual coextended row everywhere else. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} [Fintype I]

theorem actualFibreQuotientHomGoodShiftCochain_succExact31 (s : Fibre k R F)
    (a : Affine F) (J : Cochain.{u,u} (P k I))
    (hex : ∀ j : ℕ, Function.Exact (J.d (Int.ofNat j)) (J.d (Int.ofNat j+1)))
    (hin : ∀ i : ℤ, CategoryTheory.Injective (actualAmbientModuleCatAt31 J i))
    (j : ℕ) :
    Function.Exact ((actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat j))
      ((actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat j+1)) := by
  cases j with
  | zero =>
    change Function.Exact ((actualFibreQuotientHomGoodShiftCochain31 s J).d 0)
      ((actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat (0+1)))
    rw [actualFibreQuotientHomGoodShiftCochain_d_zero31 s J,
      actualFibreQuotientHomGoodShiftCochain_d_pos31 s J 0]
    exact (actualFibreQuotientHomGoodShiftLow_exact_iff31 s J).2
      (actualFibreQuotientHomCochain_dOne_dTwo_exact31 s a J (hex 0) (hex 1) (hin 0))
  | succ j =>
    change Function.Exact ((actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat (j+1)))
      ((actualFibreQuotientHomGoodShiftCochain31 s J).d (Int.ofNat ((j+1)+1)))
    rw [actualFibreQuotientHomGoodShiftCochain_d_pos31 s J j,
      actualFibreQuotientHomGoodShiftCochain_d_pos31 s J (j+1)]
    exact actualFibreQuotientHomCochain_positiveExact31 s a J (Int.ofNat (j+1))
      (hex (j+1)) (hex ((j+1)+1)) (hin _)

#print axioms actualFibreQuotientHomGoodShiftCochain_succExact31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
