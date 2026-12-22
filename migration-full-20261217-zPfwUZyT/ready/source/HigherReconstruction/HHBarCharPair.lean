import HigherReconstruction.HHBarCharPoint
import HigherReconstruction.HHBarCharResidual
import HigherReconstruction.DiagonalActionUnit
import HigherReconstruction.DiagonalGradedClasses

/-!
# §2.3: reduction of the value of a lifted Koszul operator

The lift used here is the actual corrected exterior quantization.
Its value on any element, followed by diagonal augmentation and
restriction to the closed point, factors through constant coefficients.
The supertrace pairing detects every Laurent matrix coefficient.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000

def residueSection (k I : Type*) [Field k] : Periodic k →+* Target k I :=
  AddMonoidAlgebra.mapRangeRingHom ℤ MvPowerSeries.C

omit [DecidableEq I] [Fintype I] [CharZero k] in
theorem section_id (I : Type*) (x : Periodic k) : origin k I (residueSection k I x) = x := by
  ext i
  rw [origin_coeff,residueSection,AddMonoidAlgebra.mapRangeRingHom_apply]
  exact MvPowerSeries.constantCoeff_C _

abbrev Form (k I : Type*) [Field k] := Residual.Forms (Target k I) (Option I)

def constant (k I : Type*) [Field k] :
    Form k I →+* Residual.Forms (Periodic k) (Option I) :=
  Residual.reduce (origin k I)

def entry (F : P k I) (z : Ext (S k I) (SourceVectors k I)) :
    Form k I →ₛₗ[origin k I] Periodic k where
  toFun x := origin k I (read k I (liftEnd F x z))
  map_add' x y := by
    rw [liftEnd,liftEnd,liftEnd,map_add,map_add,LinearMap.add_apply,map_add,map_add]
  map_smul' a x := by
    have h : cLiftExterior (a • x) = sectionMap a • cLiftExterior x :=
      SemilinearExterior.map_scalar sectionMap cVectorLift a x
    rw [liftEnd,liftEnd,h,map_smul,LinearMap.smul_apply,map_smul,smul_S,
      specialize_section,map_mul,smul_eq_mul]

omit [CharZero k] in
theorem entry_eq (F : P k I) (z : Ext (S k I) (SourceVectors k I))
    {x y : Form k I} (h : constant k I x = constant k I y) :
    origin k I (read k I (liftEnd F x z)) = origin k I (read k I (liftEnd F y z)) :=
  Residual.descend (origin k I) (residueSection k I) (section_id I) (entry F z) h

omit [CharZero k] [DecidableEq I] in
theorem pair_at_origin {x y : ordinary k I}
    (h : ∀ f, origin k I (pairing x f) = origin k I (pairing y f)) :
    small k I x = small k I y := by
  apply coeffs_ext
  intro i j
  rw [small_entry,small_entry]
  have e := h (units (S k I) I (j,i))
  rw [pair_unit,pair_unit] at e
  unfold twist at e
  split at e
  · exact e
  · rw [map_neg,map_neg,neg_inj] at e
    exact e

omit [CharZero k] in
theorem class_at_origin (x y : cycles (ordinaryK b) n) (h : small k I x.val.val = small k I y.val.val) :
    cls (ordinaryK b) n x = cls (ordinaryK b) n y := by
  obtain ⟨m,rfl⟩ : ∃ m : ℤ, n=m+1 := ⟨n-1,by omega⟩
  rw [cls_eq,boundary_at]
  exact origin_compare _ _ x.property y.property h

variable (hb : Splits F b)
theorem same_value {x y : cycles (DiagonalForms.complex F) n}
    (h : constant k I x.val.val = constant k I y.val.val)
    (z : cycles ((probeH hb).c ()) 0) :
    small k I (sendB hb n (hit hb (DiagonalForms.lifted F x) z)).val.val =
      small k I (sendB hb n (hit hb (DiagonalForms.lifted F y) z)).val.val := by
  apply pair_at_origin
  intro f
  rw [send_actual,send_actual]
  exact entry_eq F (z.val.val f) h

#print axioms entry_eq
#print axioms class_at_origin
#print axioms same_value
end HigherReconstruction.Characteristic.K
