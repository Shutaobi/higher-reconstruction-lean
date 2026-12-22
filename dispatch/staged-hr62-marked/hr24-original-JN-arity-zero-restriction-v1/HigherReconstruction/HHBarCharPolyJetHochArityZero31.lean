import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31
import HigherReconstruction.HHBarCharPrismOriginalArityZero31

/-! Actual arity-zero component with its *projected internal* differential,
not a claim that the full Hochschild differential preserves arity zero. -/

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

def literalPolyJetHochZeroAt31 (i : Bool) : Cochain (RelativeJetRing k N) where
  X p := (M.literalPolyJetArrows31 S h i i N).X (p + 1)
  d p := -((M.literalPolyJetArrows31 S h i i N).d (p + 1))
  dd p x := by
    let C := M.literalPolyJetArrows31 S h i i N
    change -(C.d (p + 1 + 1) (-(C.d (p + 1) x))) = 0
    simp only [map_neg, C.dd, neg_zero]

def literalPolyJetHochZeroPair31 : Cochain (RelativeJetRing k N) where
  X p := ∀ i : Bool, (M.literalPolyJetHochZeroAt31 S h N i).X p
  d p :=
    { toFun z i := (M.literalPolyJetHochZeroAt31 S h N i).d p (z i)
      map_add' z w := by
        funext i
        exact ((M.literalPolyJetHochZeroAt31 S h N i).d p).map_add (z i) (w i)
      map_smul' c z := by
        funext i
        exact ((M.literalPolyJetHochZeroAt31 S h N i).d p).map_smul c (z i) }
  dd p z := by
    funext i
    exact (M.literalPolyJetHochZeroAt31 S h N i).dd p (z i)

def literalPolyJetHochZeroRestrict31 (i : Bool) :
    Chain (M.literalPolyJetHochZeroPair31 S h N) (M.literalPolyJetHochZeroAt31 S h N i) where
  app _ := { toFun z := z i, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  comm _ _ := rfl

abbrev literalPolyHochZeroRep31 (p : ℤ) :=
  ∀ i : Bool, (M.morphisms i i S h).X (p + 1)

def literalPolyJetHochZeroReduce31 (p : ℤ) :
    M.literalPolyHochZeroRep31 S h p →ₛₗ[Ideal.Quotient.mk (relativeJetIdeal k N)]
      (M.literalPolyJetHochZeroPair31 S h N).X p where
  toFun z i := M.literalPolyJetReduce31 S h i i N (p + 1) (z i)
  map_add' z w := by
    funext i
    exact (M.literalPolyJetReduce31 S h i i N (p + 1)).map_add (z i) (w i)
  map_smul' c z := by
    funext i
    exact (M.literalPolyJetReduce31 S h i i N (p + 1)).map_smulₛₗ c (z i)

theorem literalPolyJetHochZeroRestrict_reduce31 (p : ℤ) (i : Bool)
    (z : M.literalPolyHochZeroRep31 S h p) :
    (M.literalPolyJetHochZeroRestrict31 S h N i).app p (M.literalPolyJetHochZeroReduce31 S h N p z) =
      M.literalPolyJetReduce31 S h i i N (p + 1) (z i) := rfl

theorem literalPolyJetHochZeroRestrict_d_reduce31 (p : ℤ) (i : Bool)
    (z : M.literalPolyHochZeroRep31 S h p) :
    (M.literalPolyJetHochZeroRestrict31 S h N i).app (p + 1)
        ((M.literalPolyJetHochZeroPair31 S h N).d p (M.literalPolyJetHochZeroReduce31 S h N p z)) =
      M.literalPolyJetReduce31 S h i i N (p + 1 + 1) (-((M.morphisms i i S h).d (p + 1) (z i))) := by
  change -((M.literalPolyJetArrows31 S h i i N).d (p + 1)
      (M.literalPolyJetReduce31 S h i i N (p + 1) (z i))) =
    M.literalPolyJetReduce31 S h i i N (p + 1 + 1) (-((M.morphisms i i S h).d (p + 1) (z i)))
  rw [M.literalPolyJetD_reduce31 S h i i N (p + 1), map_neg]

#print axioms literalPolyJetHochZeroRestrict31
#print axioms literalPolyJetHochZeroRestrict_reduce31
#print axioms literalPolyJetHochZeroRestrict_d_reduce31
end HigherReconstruction.Characteristic.K.Axis.Omission
