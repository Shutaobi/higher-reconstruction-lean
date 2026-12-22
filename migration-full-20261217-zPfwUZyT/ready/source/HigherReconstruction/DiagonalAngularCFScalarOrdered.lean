import HigherReconstruction.DiagonalAngularCFScalarComponent
import HigherReconstruction.DiagonalAngularCFOrderedBasis
import HigherReconstruction.OddRoofCFChange
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
open HigherReconstruction HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open HigherReconstruction.Characteristic HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open Weight (Key Labels)
open Weight.CellLink (vector joint joint_eq vector_slot vector_unit straight)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 45000
universe z
variable {k h I : Type} [Field k] [Field h] [Fintype I] [DecidableEq I] [CharZero k] [CharZero h]
variable (o : Labels I)

def orderedIndex : E (palette (k:=k) o) ≃ E (palette (k:=h) o) :=
  Equiv.prodCongr ((selectedLabels (k:=k) o).symm.trans (selectedLabels (k:=h) o)) (Equiv.refl ℤ)

theorem orderedIndex_apply (T : Finset I) (r : ℤ) :
    orderedIndex (k:=k) (h:=h) o (selectedLabels o T,r) =
      (selectedLabels o T,r) := by
  change (selectedLabels (k:=h) o ((selectedLabels (k:=k) o).symm (selectedLabels (k:=k) o T)),r) = _
  rw [Equiv.symm_apply_apply]

def coherent (f : k →+* h) : Coherent f (palette (k:=k) o) (palette (k:=h) o) where
  index := orderedIndex o
  period := fun _ => rfl
  grade := by
    rintro ⟨i,r⟩
    obtain ⟨T,rfl⟩ := (selectedLabels (k:=k) o).surjective i
    rw [orderedIndex_apply]
    change ((palette (k:=h) o).size (selectedLabels o T) : ℤ) - 1 + Unfold.step false*r =
      ((palette (k:=k) o).size (selectedLabels o T) : ℤ) - 1 + Unfold.step false*r
    rw [selected_size,selected_size]
  monomial := by
    rintro ⟨i,r⟩
    obtain ⟨T,rfl⟩ := (selectedLabels (k:=k) o).surjective i
    rw [orderedIndex_apply,Palette.basic_eq,Palette.basic_eq]
    change period h r • vector o h T = Coefficients.map f (period k r • vector o k T)
    simp only [Coefficients.period_smul,Weight.CellLink.vector,Coefficients.wedge_eq]

variable {K : Type z} [Field K] [LinearOrder K]

/-- Invocation in phases: instantiate the measured chart in ℝ, take
the standard ℝ→ℂ map, use the actual shared ordered wedge bases.
Only the cited real polynomial CF A.5 identity is assumed here. -/
theorem measured_A5_change (f : k →+* h) (A : Star.Analytic K k)
    (H : PropositionA5 A o (palette (k:=k) o)) :
    A5 (A.changeScalar f) o (palette (k:=h) o) := by
  apply (dictionary _ _ _).mp
  exact seven_lift f (coherent o f).index (bilateral o) (bilateral o)
    (Grid.CFSource.B_map f o) (coherent o f).grade (coherent o f).period
    ((coherent o f).component_lift A o) H

#print axioms coherent
#print axioms measured_A5_change
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Unsuspend.Scalar
end
