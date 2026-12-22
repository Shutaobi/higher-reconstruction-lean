import HigherReconstruction.OddRoofDRLiteralEmpty
import HigherReconstruction.OddRoofDRLiteralSourceCoderivation
import HigherReconstruction.OddRoofDRFixedSumOperators

/-! Compatibility with the scalar summand on both literal tensor sums.
The reduced coalgebra is the positive-length kernel; no empty-input
component of the Taylor lift creates a positive word, and neither
coderivation sends any tensor to a nonzero scalar. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
open DiscChart InvariantCut
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped TensorProduct DirectSum Classical
set_option Elab.async false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 130000
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ} (T : Series P W) (o : Weight.Labels I)
local notation "A" => Mixed.Grade k I W 1
local notation "D" => TargetAction.Degree P W
local notation "E" => sourceFamily k I W
local notation "B" => SourcePair.asFixed (k:=k) (W:=W) o
local notation "π₁" => IndexedTensor.projection (k:=k) E 0

def sourceAug : sourceCarrier k I W →ₗ[k] k := (emptyScalar A).comp π₁
def targetAug : Carrier P W →ₗ[k] k := (emptyScalar D).comp (projection P W 0)
def sourceVac : sourceCarrier k I W := sourceInclude 0 (emptyWord A)
def targetVac : Carrier P W := includeLength P W 0 (emptyWord D)
local notation "εE" => sourceAug (k:=k) (I:=I) (W:=W)
local notation "εG" => targetAug (P:=P) (W:=W)

theorem Taylor_counit : (εG).comp (canonicalTaylor T) = εE := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change emptyScalar D (projection P W 0 (canonicalTaylor T (sourceInclude n x))) =
    emptyScalar A (DirectSum.component k ℕ E 0 (DirectSum.lof k ℕ E n x))
  rw [canonicalTaylor_read]
  cases n with
  | zero => rw [DirectSum.component.lof_self,Taylor_scalar]
  | succ n =>
    rw [TaylorDefect.F_no_zero_blocks T _ (Nat.zero_lt_succ n),LinearMap.zero_apply,
      DirectSum.component.of,dif_neg (Nat.succ_ne_zero n),map_zero,map_zero]

theorem Taylor_reduced_iff (x : sourceCarrier k I W) :
    projection P W 0 (canonicalTaylor T x) = 0 ↔ π₁ x = 0 := by
  have e : emptyScalar D (projection P W 0 (canonicalTaylor T x)) =
      emptyScalar A (π₁ x) := LinearMap.congr_fun (Taylor_counit T) x
  constructor
  · intro h
    apply emptyScalar_injective A
    rw [← e,h,map_zero,map_zero]
  · intro h
    apply emptyScalar_injective D
    rw [e,h,map_zero,map_zero]

theorem Taylor_coaugmentation : canonicalTaylor T sourceVac = targetVac := by
  rw [sourceVac,canonicalTaylor_column,Finset.sum_range_one,Taylor_empty,targetVac]

omit [CharZero k] in
theorem source_no_constant :
    (εE).comp (sourceDifferential o) = 0 := by
  have h : (π₁).comp (sourceDifferential o) = 0 := by
    rw [sourceDifferential,IndexedTensor.binaryDirect_read,SourcePair.fixed_at_one_zero,
      LinearMap.zero_comp]
  rw [sourceAug,LinearMap.comp_assoc,h,LinearMap.comp_zero]

theorem target_no_constant :
    (εG).comp (totalDifferential P W) = 0 := by
  rw [targetAug,LinearMap.comp_assoc,totalDifferential_zero_output,LinearMap.comp_zero]

omit [CharZero k] in
theorem source_kills_empty :
    sourceDifferential (k:=k) (W:=W) o sourceVac = 0 :=
  IndexedTensor.binaryDirect_zero E B (emptyWord A)

theorem target_kills_empty :
    totalDifferential P W targetVac = 0 := by
  rw [targetVac,totalDifferential,LinearMap.add_apply,totalUnary_at,totalBinary_at_zero,
    unaryFixed_zero_length,LinearMap.zero_apply,map_zero,zero_add]

#print axioms Taylor_counit
#print axioms Taylor_coaugmentation
#print axioms Taylor_reduced_iff
#print axioms source_no_constant
#print axioms target_no_constant
#print axioms source_kills_empty
#print axioms target_kills_empty
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetInvariant.SumLength
