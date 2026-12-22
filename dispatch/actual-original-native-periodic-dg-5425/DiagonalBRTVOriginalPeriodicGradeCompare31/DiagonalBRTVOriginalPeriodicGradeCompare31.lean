import HigherReconstruction.DiagonalBRTVOriginalTableRawChainsHCompare31
import HigherReconstruction.DiagonalBRTVOriginalTableHOnly31

/-! Actual cohomological Cat of the native table and the canonical
grade comparison. The source is the genuine raw Chains, the target
uses the table's actual H* quotient, and both chosen Dist predicates
remain explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita
universe u v
variable {k : Type u} [Field k] {S : Type v} (T : Table.{u,u,v} k S)
variable (distH : actualTableRawSumDistType31 (actualTableHOnly31 T))
local notation "C₀" => actualTableRawSumCat31 (actualTableHOnly31 T) distH

def actualTablePeriodicHGradeEquiv31 (X Y : S) (i : ℤ) :
    letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 T) distH
    T.Hom X Y i ≃ₗ[k] (C₀).space k X Y i :=
  actualTableRawSumGradeEquiv31 (actualTableHOnly31 T) X Y i

theorem actualTablePeriodicHGradeEquiv_one_val31 (X : S) :
    (actualTablePeriodicHGradeEquiv31 T distH X X 0 (T.ident X)).val = (C₀).one X :=
  rfl

theorem actualTablePeriodicHGradeEquiv_mul_val31 {X Y Z : S} {i j : ℤ}
    (a : T.Hom X Y i) (b : T.Hom Y Z j) :
    (actualTablePeriodicHGradeEquiv31 T distH X Z (i+j) (T.comp (add_comm j i) b a)).val =
      (C₀).mul (actualTablePeriodicHGradeEquiv31 T distH X Y i a).val
        (actualTablePeriodicHGradeEquiv31 T distH Y Z j b).val :=
  (actualTableRawSumMul_at_to31 (actualTableHOnly31 T) (add_comm j i) b a).symm

variable (distR : actualTableRawSumDistType31 T)
local notation "B₀" => actualTableRawChains31 T distR

def actualTablePeriodicDGGradeCompare31 (X Y : S) (i : ℤ) :
    letI := actualTableRawSumCatEnriched31 (actualTableHOnly31 T) distH
    (B₀).H X Y i ≃ₗ[k] (C₀).space k X Y i :=
  (actualTableRawChainsHCompare31 T distR X Y i).symm.trans
    (actualTablePeriodicHGradeEquiv31 T distH X Y i)

theorem actualTablePeriodicDGGradeCompare_onNative31 (X Y : S) (i : ℤ) (x : T.Hom X Y i) :
    actualTablePeriodicDGGradeCompare31 T distH distR X Y i
      (actualTableRawChainsHCompare31 T distR X Y i x) =
        actualTablePeriodicHGradeEquiv31 T distH X Y i x :=
  congrArg (actualTablePeriodicHGradeEquiv31 T distH X Y i)
    ((actualTableRawChainsHCompare31 T distR X Y i).symm_apply_apply x)

#print axioms actualTablePeriodicHGradeEquiv31
#print axioms actualTablePeriodicHGradeEquiv_one_val31
#print axioms actualTablePeriodicHGradeEquiv_mul_val31
#print axioms actualTablePeriodicDGGradeCompare_onNative31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
