import HigherReconstruction.HHBarCharPolyJetHochArityZeroActions31
import HigherReconstruction.HHBarCharPolyJetMixedStrictComp31

/-! Both actual restricted endpoint actions agree with native mixed Hom
composition, by the already isolated strict composition proof. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (N : ℕ)

theorem literalPolyJetHochZeroActions_mixedRead31 (i j : Bool) (p q : ℤ)
    (z : (M.literalPolyJetHochZeroPair31 S h N).X p) (f : M.literalPolyJetHomTerm31 S h i j N q) :
    (M.literalPolyJetMixedReadEquiv31 S h i j N (p + 1 + q)
      (M.literalPolyJetHochZeroActions31 S h N i j p q z f).1,
      M.literalPolyJetMixedReadEquiv31 S h i j N (p + 1 + q)
        (M.literalPolyJetHochZeroActions31 S h N i j p q z f).2) =
    (M.literalPolyJetRightNaturalComp31 S h i j j N rfl
        (M.literalPolyJetMixedReadEquiv31 S h j j N (p + 1)
          ((M.literalPolyJetHochZeroRestrict31 S h N j).app p z))
        (M.literalPolyJetMixedReadEquiv31 S h i j N q f),
      M.literalPolyJetRightNaturalComp31 S h i i j N (show q + (p + 1) = p + 1 + q by omega)
        (M.literalPolyJetMixedReadEquiv31 S h i j N q f)
        (M.literalPolyJetMixedReadEquiv31 S h i i N (p + 1)
          ((M.literalPolyJetHochZeroRestrict31 S h N i).app p z))) := by
  apply Prod.ext
  · exact (M.literalPolyJetMixedRead_comp31 S h i j j N rfl
      ((M.literalPolyJetHochZeroRestrict31 S h N j).app p z) f).symm
  · exact (M.literalPolyJetMixedRead_comp31 S h i i j N (show q + (p + 1) = p + 1 + q by omega)
      f ((M.literalPolyJetHochZeroRestrict31 S h N i).app p z)).symm

#print axioms literalPolyJetHochZeroActions_mixedRead31
end HigherReconstruction.Characteristic.K.Axis.Omission
