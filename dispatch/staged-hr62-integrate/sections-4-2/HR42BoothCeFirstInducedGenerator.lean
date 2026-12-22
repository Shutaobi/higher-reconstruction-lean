import HigherReconstruction.HR42BoothCePrependContraction
import HigherReconstruction.HR42BoothActualWordRowDual
import HigherReconstruction.PCWordDiff

/-! In Booth's actual bar diagram, the initial restriction of h lands in
the induced term k·e tensor R via the original row functional. Both the
literal insertion and its augmentation are read in the same Q. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCTensor.Words PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {R G : Type u} [CommRing R] [AddCommGroup G] [Module R G]
    (k : Type u) [Field k] [Algebra k R] [Module k G] [IsScalarTower k R G]
    (E : Corner R G)

theorem boothOriginalCeColumnScalar_eq (x : N R (E.data k)) :
    boothCeColumnScalarRead R (E.data k) (scalar_bijective k E) x =
      boothWordRowDual k E (eR R (E.data k)) x := by
  calc
    _ = coefficient R (E.data k) (scalar_bijective k E)
        (boothWordRowColProduct k E (eR R (E.data k)) x) :=
      congrArg (coefficient R (E.data k) (scalar_bijective k E)) (Subtype.ext rfl)
    _ = _ := boothWordRowColCoefficient k E (eR R (E.data k)) x

def boothOriginalCeFirstStageInc : R →ₗ[k] Term k R (N R (E.data k)) 1 :=
  TensorProduct.mk k (N R (E.data k)) R (eL R (E.data k))

def boothOriginalCeFirstStageRead : Term k R (N R (E.data k)) 1 →ₗ[k] R :=
  TensorProduct.lift ((LinearMap.mul k R).comp
    ((boothWordRowDual k E (eR R (E.data k))).restrictScalars k))

theorem boothOriginalCeFirstStageSplit (r : R) :
    boothOriginalCeFirstStageRead k E (boothOriginalCeFirstStageInc k E r) = r := by
  change boothWordRowDual k E (eR R (E.data k)) (eL R (E.data k)) * r = r
  rw [boothWordRowDual_apply]
  change E.p (E.e (E.e (E.j 1))) * r = r
  simp only [Corner.e_apply, E.split, one_mul]

theorem boothOriginalCeFirstStage_injective :
    Function.Injective (boothOriginalCeFirstStageInc k E) :=
  Function.LeftInverse.injective (boothOriginalCeFirstStageSplit k E)

theorem boothOriginalCeFirstStage_right (r a : R) :
    rightAct k R (N R (E.data k)) 1 (boothOriginalCeFirstStageInc k E r) a =
      boothOriginalCeFirstStageInc k E (r*a) := by
  change rightAct k R (N R (E.data k)) (0+1) (eL R (E.data k) ⊗ₜ[k] r) a =
    eL R (E.data k) ⊗ₜ[k] (r*a)
  rw [rightAct_succ]

theorem boothOriginalCeFirstStageH (x : N R (E.data k)) :
    boothCePrepend R (E.data k) (scalar_bijective k E) 0 x =
      boothOriginalCeFirstStageInc k E (boothWordRowDual k E (eR R (E.data k)) x) := by
  change boothOriginalCeFirstStageInc k E (boothCeColumnScalarRead
    R (E.data k) (scalar_bijective k E) x) = _
  rw [boothOriginalCeColumnScalar_eq]

theorem boothOriginalCeFirstStageH_word (x : N R (E.data k)) :
    enc R (E.data k) 1
      (boothOriginalCeFirstStageInc k E (boothWordRowDual k E (eR R (E.data k)) x)) =
      (E.data k).hc * (E.data k).i x.val := by
  rw [← boothOriginalCeFirstStageH, boothCePrepend_read, enc_zero]

theorem boothOriginalCeFirstStageH_aug (x : N R (E.data k)) :
    enc R (E.data k) 0 (D k R (N R (E.data k)) 0
      (boothOriginalCeFirstStageInc k E (boothWordRowDual k E (eR R (E.data k)) x))) =
      (E.data k).i E.e * (E.data k).i x.val := by
  rw [← d_enc, boothOriginalCeFirstStageH_word, (E.data k).leibniz, (E.data k).d_h,
    (E.data k).d_i, mul_zero, add_zero]

#print axioms boothOriginalCeFirstStageH_word
#print axioms boothOriginalCeFirstStageH_aug
#print axioms boothOriginalCeFirstStage_right
#print axioms boothOriginalCeFirstStage_injective
end HigherReconstruction.FiniteQuotient.Recognition
end
