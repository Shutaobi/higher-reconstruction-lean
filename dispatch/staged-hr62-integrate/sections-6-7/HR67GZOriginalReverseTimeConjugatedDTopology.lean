import HigherReconstruction.HR67GZOriginalReverseTimeConjugatedDAlgebraic
import HigherReconstruction.HR67GZOriginalReverseTimeParityTopology

/-! The actual test of the conjugated differential on the same
literal alphabet. It is the finite test obtained by applying the
same diagonal transpose, the original differential transpose, and
the same diagonal transpose again. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal

open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical

universe u
variable {k I J : Type u} [Field k]
    (q : GradedQuiver I J) (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

local notation "Γq" => (PCDual.GZ.gamma q)
local notation "Tq" => (Test k I (Letter I J) (PCDual.GZ.gamma q))
local notation "Aq" => ((PCDual.GZ.gamma q).Path → k)
local notation "Sq" => (originalReverseTimeParity (k:=k) q)
local notation "Dq" => (originalReverseTimeConjugatedD q E)

def originalReverseTimeConjugatedTest (p : (PCDual.GZ.gamma q).Path) : Tq :=
  let s := toTest Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q)
  s (toTest E.d E.continuous (s (test k I (Letter I J) Γq p)))

theorem originalReverseTimeConjugatedD_coeffFun_test
    (p : (PCDual.GZ.gamma q).Path) (x : Dual k Tq) :
    coeffFun Dq p x = x (originalReverseTimeConjugatedTest q E p) := by
  let s := toTest Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q)
  let m := toTest E.d E.continuous
  let z : Tq := test k I (Letter I J) Γq p
  let L := (chart (k:=k) (q:=Γq)).values
  have hchart (B : Module.End k Aq) (y : Dual k Tq) :
      L (du B y) = B (L y) := by
    change L (L.symm (B (L y))) = B (L y)
    exact L.apply_symm_apply _
  have hs (y : Dual k Tq) : du Sq y = transpose s y :=
    du_eq Sq (originalReverseTimeParity_coeffFun_continuous (k:=k) q) y
  have hm (y : Dual k Tq) : du E.d y = transpose m y :=
    du_eq E.d E.continuous y
  change coeffFun Dq p x = x (s (m (s z)))
  calc
    _ = L (du Sq (du E.d (du Sq x))) p := by
      change Dq (L x) p = L (du Sq (du E.d (du Sq x))) p
      simp only [hchart, originalReverseTimeConjugatedD_apply]
    _ = (du Sq (du E.d (du Sq x))) z := chart_test _ p
    _ = (transpose s (transpose m (transpose s x))) z := by simp only [hs, hm]
    _ = _ := by simp only [transpose_apply]

theorem originalReverseTimeConjugatedD_coeffFun_continuous (p : (PCDual.GZ.gamma q).Path) :
    @Continuous _ _ (weak k Tq) ⊥ (coeffFun Dq p) := by
  have h : (fun x : Dual k Tq => coeffFun Dq p x) =
      (fun x : Dual k Tq => x (originalReverseTimeConjugatedTest q E p)) :=
    funext (originalReverseTimeConjugatedD_coeffFun_test q E p)
  change @Continuous _ _ (weak k Tq) ⊥ (fun x : Dual k Tq => coeffFun Dq p x)
  rw [h]
  exact eval_continuous (originalReverseTimeConjugatedTest q E p)

#print axioms originalReverseTimeConjugatedD_coeffFun_test
#print axioms originalReverseTimeConjugatedD_coeffFun_continuous
end HigherReconstruction.PCDual.GZ.Literal
end
