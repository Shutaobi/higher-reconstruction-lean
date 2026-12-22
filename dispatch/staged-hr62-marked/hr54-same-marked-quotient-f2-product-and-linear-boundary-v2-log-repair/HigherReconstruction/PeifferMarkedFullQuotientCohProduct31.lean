import HigherReconstruction.PeifferMarkedFullQuotientUnary31
import HigherReconstruction.HHPeriodProduct

/-! The binary product of the original full quotient's literal
cohomology, with the already accepted unary representative section. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

def markedFullCycleProduct31 {i j l : ℤ} (e : i+j=l) :
    MarkedFullCycle31 W i →ₗ[k] MarkedFullCycle31 W j →ₗ[k] MarkedFullCycle31 W l :=
  LinearMap.mk₂ k (fun x y => Periodic.product (A := full W) x y e)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

theorem markedFullCoeffCycle_unitVal31 :
    (markedFullCoeffCycle31 W 1).val = (1 : (full W).T) := by
  change W.i 1 = (1 : W.Q)
  exact map_one W.i

abbrev markedFullUnitClass31 :=
  markedFullCycleClass31 W 0 (markedFullCoeffCycle31 W 1)

variable (c : (balanced W).Choice)

def markedFullCohProduct31 {i j l : ℤ} (e : i+j=l) :
    COS.H (full W) i →ₗ[k] COS.H (full W) j →ₗ[k] COS.H (full W) l :=
  ((markedFullCycleProduct31 W e).compl₁₂ (markedFullUnary31 W c i)
      (markedFullUnary31 W c j)).compr₂ (markedFullCycleClass31 W l)

theorem markedFullCohProduct_apply31 {i j l : ℤ} (e : i+j=l)
    (x : COS.H (full W) i) (y : COS.H (full W) j) :
    markedFullCohProduct31 W c e x y =
      markedFullCycleClass31 W l (Periodic.product (A := full W)
        (markedFullUnary31 W c i x) (markedFullUnary31 W c j y) e) := rfl

theorem markedFullCohProduct_mk31 {i j l : ℤ} (e : i+j=l)
    (x : MarkedFullCycle31 W i) (y : MarkedFullCycle31 W j) :
    markedFullCohProduct31 W c e (markedFullCycleClass31 W i x)
        (markedFullCycleClass31 W j y) =
      markedFullCycleClass31 W l (Periodic.product (A := full W) x y e) := by
  rw [markedFullCohProduct_apply31]
  exact Periodic.product_congr (A := full W) e
    (markedFullUnary_read31 W c i (markedFullCycleClass31 W i x))
    (markedFullUnary_read31 W c j (markedFullCycleClass31 W j y))

theorem markedFullCohProduct_unitLeft31 (j : ℤ) (y : COS.H (full W) j) :
    markedFullCohProduct31 W c (zero_add j) (markedFullUnitClass31 W) y = y := by
  rw [markedFullCohProduct_apply31, markedFullUnitClass31, markedFullUnary_unit31]
  have he : Periodic.product (A := full W) (markedFullCoeffCycle31 W 1)
      (markedFullUnary31 W c j y) (zero_add j) = markedFullUnary31 W c j y := by
    apply Subtype.ext
    change (markedFullCoeffCycle31 W 1).val * (markedFullUnary31 W c j y).val =
      (markedFullUnary31 W c j y).val
    rw [markedFullCoeffCycle_unitVal31, one_mul]
  rw [he]
  exact markedFullUnary_read31 W c j y

theorem markedFullCohProduct_unitRight31 (i : ℤ) (x : COS.H (full W) i) :
    markedFullCohProduct31 W c (add_zero i) x (markedFullUnitClass31 W) = x := by
  rw [markedFullCohProduct_apply31, markedFullUnitClass31, markedFullUnary_unit31]
  have he : Periodic.product (A := full W) (markedFullUnary31 W c i x)
      (markedFullCoeffCycle31 W 1) (add_zero i) = markedFullUnary31 W c i x := by
    apply Subtype.ext
    change (markedFullUnary31 W c i x).val * (markedFullCoeffCycle31 W 1).val =
      (markedFullUnary31 W c i x).val
    rw [markedFullCoeffCycle_unitVal31, mul_one]
  rw [he]
  exact markedFullUnary_read31 W c i x

#print axioms markedFullCohProduct_mk31
#print axioms markedFullCohProduct_unitLeft31
#print axioms markedFullCohProduct_unitRight31
end HigherReconstruction.PeifferBar.Adjoined
