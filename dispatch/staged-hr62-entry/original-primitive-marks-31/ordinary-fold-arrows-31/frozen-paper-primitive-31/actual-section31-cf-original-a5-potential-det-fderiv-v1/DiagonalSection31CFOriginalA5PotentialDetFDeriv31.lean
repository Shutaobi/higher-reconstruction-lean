import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedDetFDeriv31
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! At a corner center the ordered local primitive map is C² on the
ambient chart. This differentiates precisely its frozen determinant,
with the tangent in the row slot and the actual arc in the column slot. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

theorem cf31OriginalPotentialDet_fderivApply31
    (f : E → Fin m → ℝ) (x : E) (hf : ContDiffAt ℝ 2 f x)
    (v : Fin m → E) (w : E) :
    fderiv ℝ (fun y => (Matrix.of (fun (i j : Fin m) =>
      fderiv ℝ f y (v i) j)).det) x w =
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : Fin m,
          (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, fderiv ℝ f x (v (σ j)) j) *
          fderiv ℝ (fderiv ℝ f) x w (v (σ i)) i := by
  let C := Fin m → ℝ
  let H : E →L[ℝ] E →L[ℝ] C := fderiv ℝ (fderiv ℝ f) x
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hH : HasFDerivAt (fderiv ℝ f) H x := hD.differentiableAt_one.hasFDerivAt
  let M (y : E) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j => fderiv ℝ f y (v i) j)
  let R (i : Fin m) : E →L[ℝ] C :=
    (ContinuousLinearMap.apply ℝ C (v i)).comp H
  let L (i j : Fin m) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp (R i)
  have hL (i j : Fin m) : HasFDerivAt (fun y => M y i j) (L i j) x := by
    have hR : HasFDerivAt (fun y => fderiv ℝ f y (v i)) (R i) x :=
      (ContinuousLinearMap.apply ℝ C (v i)).hasFDerivAt.comp x hH
    exact hasFDerivAt_pi'.mp hR j
  exact cf31OriginalOrderedDet_fderivApply31 M x L hL w

#print axioms cf31OriginalPotentialDet_fderivApply31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
