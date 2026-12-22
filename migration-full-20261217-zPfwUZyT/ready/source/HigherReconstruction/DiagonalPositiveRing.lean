import HigherReconstruction.DiagonalPositiveCentral
import HigherReconstruction.DiagonalGradedProduct

/-! # The literal degree-zero Koszul quotient is a commutative ring -/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k]

abbrev Z := cycles (complex F) 0
abbrev A := KH F 0
abbrev cls0 := cls (complex F) 0

scoped instance multiply : Mul (A F) := ⟨exterior F (n:=0) (m:=0)⟩
scoped instance identity : One (A F) := ⟨DiagonalForms.unit F⟩

theorem cls_mul (x y : Z F) :
    cls0 F x * cls0 F y = cls0 F (wedgeCycle F x y) := exterior_cls F x y

theorem mul_assoc0 (x y z : A F) : x*y*z=x*(y*z) := by
  obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (complex F) 0).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts (complex F) 0).mkQ_surjective z
  rw [cls_mul,cls_mul,cls_mul,cls_mul]
  apply congrArg (cls0 F)
  apply Subtype.ext
  apply Subtype.ext
  exact mul_assoc _ _ _

theorem mul_comm0 (x y : A F) : x*y=y*x := by
  obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (complex F) 0).mkQ_surjective y
  rw [cls_mul,cls_mul]
  apply congrArg (cls0 F)
  apply Subtype.ext
  apply Subtype.ext
  exact Form.central (show Form (Axis k I) 0 y.val.val from y.val.property)
    (by intro m v h; cases h; rfl) x.val.val

theorem one_mul0 (x : A F) : 1*x=x := by
  obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
  change cls0 F (oneCycle F) * cls0 F x = _
  rw [cls_mul]
  apply congrArg (cls0 F)
  apply Subtype.ext
  apply Subtype.ext
  exact one_mul x.val.val

theorem mul_add0 (x y z : A F) : x*(y+z)=x*y+x*z := by
  obtain ⟨x,rfl⟩ := (exacts (complex F) 0).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (complex F) 0).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts (complex F) 0).mkQ_surjective z
  rw [← map_add,cls_mul,cls_mul,cls_mul,← map_add]
  apply congrArg (cls0 F)
  apply Subtype.ext
  apply Subtype.ext
  exact mul_add x.val.val y.val.val z.val.val

scoped instance ring0 : CommRing (A F) where
  mul_assoc := mul_assoc0 F
  mul_comm := mul_comm0 F
  one_mul := one_mul0 F
  mul_one x := (mul_comm0 F x 1).trans (one_mul0 F x)
  left_distrib := mul_add0 F
  right_distrib x y z := by rw [mul_comm0 F,mul_add0 F,mul_comm0 F z x,mul_comm0 F z y]
  zero_mul x := by
    have h := mul_add0 F x 0 0
    rw [zero_add] at h
    rw [mul_comm0 F]
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  mul_zero x := by
    have h := mul_add0 F x 0 0
    rw [zero_add] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))

#print axioms ring0
end
end HigherReconstruction.DiagonalZero
