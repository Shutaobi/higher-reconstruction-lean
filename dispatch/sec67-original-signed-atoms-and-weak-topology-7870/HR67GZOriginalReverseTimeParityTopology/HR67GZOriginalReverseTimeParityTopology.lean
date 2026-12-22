import HigherReconstruction.HR67GZOriginalReverseTimeParity

/-! The diagonal test for the same original sign involution, using the
actual literal chart and its weak topology from finitely supported
tests. Only the underlying coefficient linear map is used. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical

universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Tq" => (Test k I (Letter I J) (PCDual.GZ.gamma q))
local notation "Sq" => (originalReverseTimeParity (k:=k) q)

def originalReverseTimeDiagonalTest (p : (PCDual.GZ.gamma q).Path) : Tq :=
  originalReverseTimeWordSign (k:=k) p.arrows • test k I (Letter I J) Γq p

theorem originalReverseTimeParity_coeffFun_test (p : (PCDual.GZ.gamma q).Path)
    (x : Dual k Tq) :
    coeffFun Sq p x = x (originalReverseTimeDiagonalTest (k:=k) q p) := by
  let c : k := originalReverseTimeWordSign (k:=k) p.arrows
  let z : Tq := test k I (Letter I J) Γq p
  change Sq ((chart (k:=k) (q:=Γq)).values x) p = x (c • z)
  calc
    _ = c * (chart (k:=k) (q:=Γq)).values x p :=
      originalReverseTimeParity_apply q _ p
    _ = c * x z := congrArg (fun a : k => c * a) (chart_test x p)
    _ = _ := (map_smul x c z).symm

theorem originalReverseTimeParity_coeffFun_continuous (p : (PCDual.GZ.gamma q).Path) :
    @Continuous _ _ (weak k Tq) ⊥ (coeffFun Sq p) := by
  have h : (fun x : Dual k Tq => coeffFun Sq p x) =
      (fun x : Dual k Tq => x (originalReverseTimeDiagonalTest (k:=k) q p)) :=
    funext (originalReverseTimeParity_coeffFun_test q p)
  change @Continuous _ _ (weak k Tq) ⊥ (fun x : Dual k Tq => coeffFun Sq p x)
  rw [h]
  exact eval_continuous (originalReverseTimeDiagonalTest (k:=k) q p)

theorem originalReverseTimeParity_row (p : (PCDual.GZ.gamma q).Path) :
    row Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q) p =
      originalReverseTimeDiagonalTest (k:=k) q p := by
  apply separated (k:=k)
  intro x
  exact (row_eval Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q) x p).trans
    (originalReverseTimeParity_coeffFun_test q p x)

theorem originalReverseTimeParity_toTest (p : (PCDual.GZ.gamma q).Path) :
    toTest Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q)
      (test k I (Letter I J) Γq p) = originalReverseTimeDiagonalTest (k:=k) q p := by
  rw [toTest, test, Finsupp.linearCombination_single, one_smul, originalReverseTimeParity_row]

theorem originalReverseTimeParity_du_continuous :
    @Continuous _ _ (weak k Tq) (weak k Tq) (du Sq) := by
  let C := originalReverseTimeParity_coeffFun_continuous (k:=k) q
  have h : (fun x : Dual k Tq => du Sq x) =
      (fun x : Dual k Tq => transpose (toTest Sq C) x) := funext (du_eq Sq C)
  change @Continuous _ _ (weak k Tq) (weak k Tq) (fun x : Dual k Tq => du Sq x)
  rw [h]
  exact transpose_continuous (toTest Sq C)

#print axioms originalReverseTimeParity_coeffFun_test
#print axioms originalReverseTimeParity_coeffFun_continuous
#print axioms originalReverseTimeParity_toTest
#print axioms originalReverseTimeParity_du_continuous
end HigherReconstruction.PCDual.GZ.Literal
end
