import HigherReconstruction.DiagonalBRTVCWProjectiveLineFactorization31
import HigherReconstruction.DiagonalBRTVCWFreeLineBarRightContract31
import HigherReconstruction.DiagonalBRTVCWOmegaCofaceNaturality

/-! Positive arity of the actual normalized exterior row vanishes when
the same source term is finite projective. Restrict to each literal free
line, take its verified primitive, and extend using the actual atStage
maps. No choice of splitting is added to the mathematical statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open scoped BigOperators
open FreeLineContraction31 (freeLine)
open GenericRaw (RowAt)
open GenericTensorDescend (coface)
open OmegaCofaceNaturality (coface_pre_stage)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable {M N : Coh R}
local notation "L" => freeLine R

private theorem stage_factorization31 (D : LineFactorization31 R M) (p : ℕ) :
    (∑ i : Fin D.size,
      (atStage k (M:=L) (N:=M) p (D.inc i)).comp
        (atStage k (M:=M) (N:=L) p (D.out i))) =
      (LinearMap.id : Row k M M p) := by
  calc
    _ = ∑ i : Fin D.size, atStage k (M:=M) (N:=M) p ((D.inc i).comp (D.out i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (atStage_comp k (M:=M) (N:=L) (T:=M) p (D.out i) (D.inc i)).symm
    _ = atStage k (M:=M) (N:=M) p (∑ i : Fin D.size, (D.inc i).comp (D.out i)) := by
      rw [map_sum]
    _ = _ := by rw [D.sum_id, atStage_id]

private theorem pre_all_lines31 (D : LineFactorization31 R M) (p t : ℕ)
    (g : RowAt k M N p t) :
    (∑ i : Fin D.size,
      (g.comp (atStage k (M:=L) (N:=M) p (D.inc i))).comp
        (atStage k (M:=M) (N:=L) p (D.out i))) = g := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  rw [← map_sum]
  apply congrArg g
  have hx := LinearMap.congr_fun (stage_factorization31 k R D p) x
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using hx

theorem coface_projective_closed_primitive31 [Module.Projective R M.M] (p t : ℕ)
    (g : RowAt k M N (p+1) t) (hg : coface k R M (N:=N) (p+1) t g = 0) :
    ∃ h : RowAt k M N p t, coface k R M (N:=N) p t h = g := by
  obtain ⟨D⟩ := projective_line_factorization31 R M
  let gLine (i : Fin D.size) : RowAt k L N (p+1) t :=
    g.comp (atStage k (M:=L) (N:=M) (p+1) (D.inc i))
  let hLine (i : Fin D.size) : RowAt k L N p t := rightContract31 k R p t (gLine i)
  have hLine_d (i : Fin D.size) : coface k R L (N:=N) p t (hLine i) = gLine i := by
    apply coface_positive_closed_primitive31 k R
    change coface k R L (N:=N) (p+1) t
      (g.comp (atStage k (M:=L) (N:=M) (p+1) (D.inc i))) = 0
    rw [coface_pre_stage, hg, LinearMap.zero_comp]
  refine ⟨∑ i : Fin D.size, (hLine i).comp (atStage k (M:=M) (N:=L) p (D.out i)), ?_⟩
  rw [map_sum]
  calc
    _ = ∑ i : Fin D.size, (gLine i).comp (atStage k (M:=M) (N:=L) (p+1) (D.out i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coface_pre_stage, hLine_d]
    _ = _ := pre_all_lines31 k R D (p+1) t g

#print axioms coface_projective_closed_primitive31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
