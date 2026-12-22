import HigherReconstruction.MBClean
import HigherReconstruction.KGDiff
import HigherReconstruction.BarNormalizedDefect
import HigherReconstruction.HHBarMap

/-! Apply the original tagged-vacuum insertion cancellation to the
actual native Taylor map. The temporary mask acts on the original word
basis and leaves the Taylor evaluation unchanged. In particular this
does not pick a basis or another model of the native target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "vac" => (Sigma.mk (0 : ℤ) (vacuumColumn I) : Sigma (J I))

theorem originalKoszulNative_sourceVacuumProjection31
    (m : Ops k (Sigma (J I))) (F : Words k (Sigma (J I)) →ₗ[k] (X).T)
    (hm : BarNormalizedDefect.UnitOps g vac m)
    (nil : F (word ([] : List (Sigma (J I)))) = 0)
    (normal : ∀ w : List (Sigma (J I)), vac ∈ w → 2 ≤ w.length → F (word w) = 0)
    (l r : List (Sigma (J I))) :
    F (insertionBar g m (word (l ++ vac :: r))) =
      (if !l.isEmpty then koszulSign k (degree g l) • F (word (l++r)) else 0) +
        (if !r.isEmpty then -(koszulSign k (degree g l) • F (word (l++r))) else 0) := by
  let mask : List (Sigma (J I)) → Letters k (FreeMonoid (Sigma (J I))) := fun w =>
    if vac ∈ w ∧ 2 ≤ w.length then 0 else (word w : Words k (Sigma (J I)))
  have maskNormal : Normalized vac mask := by
    intro w hu hl
    have both : vac ∈ w ∧ 2 ≤ w.length := And.intro hu hl
    exact if_pos both
  have read (w : List (Sigma (J I))) : F (mask w) = F (word w) := by
    by_cases h : vac ∈ w ∧ 2 ≤ w.length
    · have zero : mask w = 0 := if_pos h
      rw [zero,map_zero,normal w h.1 h.2]
    · exact congrArg (fun x : Letters k (FreeMonoid (Sigma (J I))) => F x) (if_neg h)
  have comp : F.comp (BarVariation.taylor mask) = F := by
    apply HigherReconstruction.HHBarMap.ext_word
    intro w
    cases w with
    | nil =>
      have ht : (BarVariation.taylor mask) (word ([] : List (Sigma (J I)))) =
          (0 : Letters k (FreeMonoid (Sigma (J I)))) :=
        BarVariation.taylor_word mask []
      change F ((BarVariation.taylor mask) (word ([] : List (Sigma (J I))))) = F (word [])
      exact (congrArg (fun x : Letters k (FreeMonoid (Sigma (J I))) => F x) ht).trans
        ((map_zero F).trans nil.symm)
    | cons a v =>
      have ht : (BarVariation.taylor mask) (word (a::v)) = mask (a::v) :=
        BarVariation.taylor_word mask (a::v)
      change F ((BarVariation.taylor mask) (word (a::v))) = F (word (a::v))
      exact (congrArg (fun x : Letters k (FreeMonoid (Sigma (J I))) => F x) ht).trans (read (a::v))
  let x : Words k (Sigma (J I)) := insertionBar g m (word (l ++ vac :: r))
  calc
    _ = F (BarVariation.taylor mask x) := (LinearMap.congr_fun comp x).symm
    _ = _ := by
      change F (BarVariation.taylor mask (insertionBar g m (word (l ++ vac :: r)))) = _
      refine (congrArg (fun y : Letters k (FreeMonoid (Sigma (J I))) => F y)
        (BarNormalizedDefect.source_unit_projection mask g m vac maskNormal hm l r)).trans ?_
      simp only [map_add,apply_ite F,map_smul,map_neg,map_zero,read]

#print axioms originalKoszulNative_sourceVacuumProjection31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
